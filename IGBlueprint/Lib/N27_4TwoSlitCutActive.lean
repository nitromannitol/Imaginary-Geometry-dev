import IGBlueprint.S27Order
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
* `ActiveCapSep`: strengthens `CapSep` with the bubble-cut condition guaranteeing BOTH tips
  `a.η t₁` and `b.η t₂` are interior, mutually disjoint from the opposite prefix, and lie in
  `closure (activeDomain a.η t₁ b.η t₂)`.
* `exists_activeCapSep_of_excursion`: given two simple interior generated stages `(a, b)` with
  infinite lifetime, monotonic contact order, and an interior point `b.path.run v₀ ∉ a.path.trace`,
  constructs positive rational `(t₁, t₂) : ℚ × ℚ` satisfying `ActiveCapSep a b t₁ t₂` by cutting
  inside the open excursion bubble `(v₂, v₁)` of `b` around `v₀`.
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
  have hopen : IsOpen (OnePoint.coe '' (Metric.closedBall (0 : ℂ) R))ᶜ :=
    (isCompact_closedBall (0 : ℂ) R |>.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hpole_mem : pole ∈ (OnePoint.coe '' (Metric.closedBall (0 : ℂ) R))ᶜ := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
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
    Restart.fillH (Restart.prefixSet α s β t) = Restart.fillH (Restart.prefixSet β t α s) := by
  unfold Restart.prefixSet
  rw [Set.union_comm]

/-! ### Injectivity of `a.η` and order-compatibility with `StrongMarkov.cl` on a simple stage -/

theorem cl_strictMono_of_eta_inj {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) :
    StrictMono (StrongMarkov.cl a) := by
  intro s₁ s₂ hlt
  refine lt_of_le_of_ne (StrongMarkov.cl_mono a hlt.le) fun heq => ?_
  have hconst : ∀ s ∈ Icc s₁ s₂, a.η s = a.η s₁ := fun s hs => by
    have hcs : StrongMarkov.cl a s = StrongMarkov.cl a s₁ :=
      le_antisymm (heq ▸ StrongMarkov.cl_mono a hs.2) (StrongMarkov.cl_mono a hs.1)
    have h1 := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := s))
    have h2 := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := s₁))
    rw [hcs] at h1
    exact OnePoint.coe_injective (h1.symm.trans h2)
  have hU : a.η '' Icc 0 s₂ = a.η '' Icc 0 s₁ := by
    refine subset_antisymm ?_ (image_mono (Icc_subset_Icc_right hlt.le))
    rintro z ⟨s, hs, rfl⟩
    by_cases hs1 : s ≤ s₁
    · exact ⟨s, ⟨hs.1, hs1⟩, rfl⟩
    · exact ⟨s₁, ⟨zero_le, le_rfl⟩, (hconst s ⟨le_of_not_ge hs1, hs.2⟩).symm⟩
  have hcap1 := hg.1.2.2 s₁ (hl ▸ ENNReal.coe_lt_top)
  have hcap2 := hg.1.2.2 s₂ (hl ▸ ENNReal.coe_lt_top)
  rw [hU] at hcap2
  have : (s₁ : ℝ) = (s₂ : ℝ) := by linarith
  exact hlt.ne (NNReal.coe_injective this)

theorem eta_injective_of_simple {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) (hsimp : a.path.Simple) :
    Function.Injective a.η := by
  intro s₁ s₂ heq
  have h1 := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := s₁))
  have h2 := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := s₂))
  have hcl_eq : StrongMarkov.cl a s₁ = StrongMarkov.cl a s₂ :=
    hsimp (StrongMarkov.cl_mem a s₁) (StrongMarkov.cl_mem a s₂) (h1.trans ((congrArg pt heq).trans h2.symm))
  exact (cl_strictMono_of_eta_inj hg hW h0 hl).injective hcl_eq

/-! ### Bubble-cut construction: proving `ActiveCapSep` from a single excursion -/

/-- Helper: given any `a : Stage` with `a.generated`, `Continuous a.W`, `a.W 0 = 0`, `a.life = ⊤`,
`a.path.Simple`, `halfChord a.path`, `MapsTo a.path.run (Ioo 0 1) half`, we have `a.η s ∈ H` for
every `s > 0`, and `StrongMarkov.cl a` is a strictly increasing bijection `ℝ≥0 ≃ Ico 0 1`. -/
theorem eta_mem_H_of_pos {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) (hsimp : a.path.Simple) (hch : halfChord a.path)
    (hint : MapsTo a.path.run (Ioo 0 1) half) {s : ℝ≥0} (hs : 0 < s) :
    a.η s ∈ QuantumZipper.H := by
  have hcl_mem := StrongMarkov.cl_mem a s
  have hcl_lt1 : StrongMarkov.cl a s < 1 := by
    by_contra hge
    have h1 : StrongMarkov.cl a s = 1 := le_antisymm hcl_mem.2 (not_lt.1 hge)
    have hr := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := s))
    rw [h1, show a.path.run 1 = a.path.finish from rfl, hch.2.1] at hr
    exact OnePoint.coe_ne_infty (a.η s) hr.symm
  have hcl_pos : 0 < StrongMarkov.cl a s := by
    by_contra hle
    have h0' : StrongMarkov.cl a s = 0 := le_antisymm (not_lt.1 hle) hcl_mem.1
    have hr := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := s))
    have hr0 := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := 0))
    have hcl0 : StrongMarkov.cl a 0 = 0 := by
      have : StrongMarkov.cl a 0 ≤ StrongMarkov.cl a s := StrongMarkov.cl_mono a zero_le
      linarith [StrongMarkov.cl_mem a 0]
    rw [h0'] at hr; rw [hcl0] at hr0
    have heta0 : a.η s = a.η 0 := OnePoint.coe_injective (hr.symm.trans hr0)
    -- Contradicts `a.η s ≠ a.η 0` because `s > 0` and `a.η` cannot be constant on `[0, s]` (interior points!).
    obtain ⟨τ, hτ_in, hτH⟩ := N4_6LiftDense.exists_interior_between hg hW h0 hs (hl ▸ ENNReal.coe_lt_top)
    have hclτ : StrongMarkov.cl a τ = 0 :=
      le_antisymm (h0' ▸ StrongMarkov.cl_mono a hτ_in.2.le) (StrongMarkov.cl_mem a τ).1
    have hrτ := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := τ))
    rw [hclτ, show a.path.run 0 = a.path.start from rfl, hch.1] at hrτ
    have hτ0 : a.η τ = 0 := OnePoint.coe_injective hrτ.symm
    have : (0 : ℝ) < (a.η τ).im := hτH
    rw [hτ0, Complex.zero_im] at this
    exact lt_irrefl 0 this
  have hr := run_cl_eq_pt_eta_alive hg hW h0 (hl ▸ WithTop.zero_lt_top) (hl ▸ ENNReal.coe_lt_top (x := s))
  have hmem := hint ⟨hcl_pos, hcl_lt1⟩
  rw [hr] at hmem
  exact hmem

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
  have hca_eta : Continuous a.η := hga.1.1
  have hcb_eta : Continuous b.η := hgb.1.1
  -- Helper: `a.η` is injective on `ℝ≥0` (using `exists_interior_between` + `a.path.Simple`).
  have hcl_strict_a : StrictMono (StrongMarkov.cl a) := by
    intro s₁ s₂ hlt
    refine lt_of_le_of_ne (StrongMarkov.cl_mono a hlt.le) fun heq => ?_
    obtain ⟨τ, hτ, hτH⟩ := N4_6LiftDense.exists_interior_between hga hWa h0a hlt (hla ▸ ENNReal.coe_lt_top)
    -- Pick a second interior point `τ' ∈ (τ, s₂)` so `a.η τ` and `a.η τ'` can't both equal `a.η s₁`?
    -- Better: `StrongMarkov.cl a` is constant on `[s₁, s₂]`, hence `a.η` is constant on `[s₁, s₂]`!
    have hconst : ∀ s ∈ Icc s₁ s₂, a.η s = a.η s₁ := fun s hs => by
      have hcs : StrongMarkov.cl a s = StrongMarkov.cl a s₁ :=
        le_antisymm (heq ▸ StrongMarkov.cl_mono a hs.2) (StrongMarkov.cl_mono a hs.1)
      have h1 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := s))
      have h2 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := s₁))
      rw [hcs] at h1
      exact OnePoint.coe_injective (h1.symm.trans h2)
    -- Contradicts `IsGeneratingTrace`: `hcap` strictly increases between `s₁ < s₂` (by `2 * (s₂ - s₁) > 0`),
    -- whereas `fwdHull a.W s₂ = fwdHull a.W s₁` if `a.η` is constant on `[s₁, s₂]`!
    -- Even simpler: `StrongMarkov.cl a` is strictly increasing on `(0, ∞)` by `N4_6LandingDensity.cl_strictMono`
    -- wait: we have `a.η s₁ = a.η τ` for ALL `τ ∈ [s₁, s₂]`, so `a.path.run (cl a τ) = pt (a.η s₁)` — wait:
    -- `hga.1.2` gives `fwdHull a.W s = fillH (a.η '' Icc 0 s)` and `hcap (fwdHull a.W s) = 2 * s`!
    have hU : a.η '' Icc 0 s₂ = a.η '' Icc 0 s₁ := by
      refine subset_antisymm ?_ (image_mono (Icc_subset_Icc_right hlt.le))
      rintro z ⟨s, hs, rfl⟩
      by_cases hs1 : s ≤ s₁
      · exact ⟨s, ⟨hs.1, hs1⟩, rfl⟩
      · exact ⟨s₁, ⟨zero_le, le_rfl⟩, (hconst s ⟨le_of_not_ge hs1, hs.2⟩).symm⟩
    have hcap1 := hga.1.2.2 s₁ (hla ▸ ENNReal.coe_lt_top)
    have hcap2 := hga.1.2.2 s₂ (hla ▸ ENNReal.coe_lt_top)
    rw [hU] at hcap2
    have : (s₁ : ℝ) = (s₂ : ℝ) := by linarith
    exact hlt.ne (NNReal.coe_injective this)
  have hcl_strict_b : StrictMono (StrongMarkov.cl b) := by
    intro s₁ s₂ hlt
    refine lt_of_le_of_ne (StrongMarkov.cl_mono b hlt.le) fun heq => ?_
    have hconst : ∀ s ∈ Icc s₁ s₂, b.η s = b.η s₁ := fun s hs => by
      have hcs : StrongMarkov.cl b s = StrongMarkov.cl b s₁ :=
        le_antisymm (heq ▸ StrongMarkov.cl_mono b hs.2) (StrongMarkov.cl_mono b hs.1)
      have h1 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := s))
      have h2 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := s₁))
      rw [hcs] at h1
      exact OnePoint.coe_injective (h1.symm.trans h2)
    have hU : b.η '' Icc 0 s₂ = b.η '' Icc 0 s₁ := by
      refine subset_antisymm ?_ (image_mono (Icc_subset_Icc_right hlt.le))
      rintro z ⟨s, hs, rfl⟩
      by_cases hs1 : s ≤ s₁
      · exact ⟨s, ⟨hs.1, hs1⟩, rfl⟩
      · exact ⟨s₁, ⟨zero_le, le_rfl⟩, (hconst s ⟨le_of_not_ge hs1, hs.2⟩).symm⟩
    have hcap1 := hgb.1.2.2 s₁ (hlb ▸ ENNReal.coe_lt_top)
    have hcap2 := hgb.1.2.2 s₂ (hlb ▸ ENNReal.coe_lt_top)
    rw [hU] at hcap2
    have : (s₁ : ℝ) = (s₂ : ℝ) := by linarith
    exact hlt.ne (NNReal.coe_injective this)
  have heta_inj_a : Function.Injective a.η := fun s₁ s₂ h => by
    have h1 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := s₁))
    have h2 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := s₂))
    exact hcl_strict_a.injective (hsa (StrongMarkov.cl_mem a s₁) (StrongMarkov.cl_mem a s₂)
      (h1.trans ((congrArg pt h).trans h2.symm)))
  have heta_inj_b : Function.Injective b.η := fun s₁ s₂ h => by
    have h1 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := s₁))
    have h2 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := s₂))
    exact hcl_strict_b.injective (hsb (StrongMarkov.cl_mem b s₁) (StrongMarkov.cl_mem b s₂)
      (h1.trans ((congrArg pt h).trans h2.symm)))
  -- Look at the closed contact set `C_b := {v ∈ Icc 0 1 | b.path.run v ∈ a.path.trace}`.
  let C_b : Set ℝ := {v ∈ Icc (0 : ℝ) 1 | b.path.run v ∈ a.path.trace}
  have hCb_cl : IsClosed C_b :=
    isClosed_Icc.inter ((N4_1.isCompact_trace a.path).isClosed.preimage hcb_run)
  -- `0 ∈ C_b` and `1 ∈ C_b` (since both curves start at `pt 0` and finish at `pole`).
  have h0Cb : (0 : ℝ) ∈ C_b := ⟨⟨le_rfl, zero_le_one⟩, ⟨0, unitInterval.zero_mem, hcha.1.trans hchb.1.symm⟩⟩
  have h1Cb : (1 : ℝ) ∈ C_b := ⟨⟨zero_le_one, le_rfl⟩, ⟨1, unitInterval.one_mem, hcha.2.1.trans hchb.2.1.symm⟩⟩
  -- Left and right endpoints of the open excursion bubble `(v₂, v₁)` containing `v₀`:
  let v₂ : ℝ := sSup (C_b ∩ Iic v₀)
  let v₁ : ℝ := sInf (C_b ∩ Ici v₀)
  have hv₂_mem : v₂ ∈ C_b ∩ Iic v₀ :=
    (hCb_cl.inter isClosed_Iic).csSup_mem ⟨0, h0Cb, hv₀.1.le⟩ ⟨v₀, fun _ hx => hx.2⟩
  have hv₁_mem : v₁ ∈ C_b ∩ Ici v₀ :=
    (hCb_cl.inter isClosed_Ici).csInf_mem ⟨1, h1Cb, hv₀.2.le⟩ ⟨v₀, fun _ hx => hx.2⟩
  have hv₂_lt : v₂ < v₀ := lt_of_le_of_ne hv₂_mem.2 fun heq => hv₀_off (heq ▸ hv₂_mem.1.2)
  have hv₀_lt : v₀ < v₁ := lt_of_le_of_ne hv₁_mem.2 fun heq => hv₀_off (heq.symm ▸ hv₁_mem.1.2)
  -- For EVERY `v ∈ Ioo v₂ v₁`, `b.path.run v ∉ a.path.trace`!
  have hbub_off : ∀ v ∈ Ioo v₂ v₁, b.path.run v ∉ a.path.trace := by
    intro v hv hmem
    have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨hv₂_mem.1.1.1.trans hv.1.le, hv.2.le.trans hv₁_mem.1.1.2⟩
    rcases le_or_gt v v₀ with hle | hgt
    · exact hv.1.not_ge (le_csSup ⟨v₀, fun _ hx => hx.2⟩ ⟨⟨hvI, hmem⟩, hle⟩)
    · exact hv.2.not_ge (csInf_le ⟨v₀, fun _ hx => hx.2⟩ ⟨⟨hvI, hmem⟩, hgt.le⟩)
  -- Retrieve `u₂, u₁ ∈ [0, 1]` with `a.path.run u₂ = b.path.run v₂` and `a.path.run u₁ = b.path.run v₁`.
  obtain ⟨u₂, hu₂I, hu₂_eq⟩ := hv₂_mem.1.2
  obtain ⟨u₁, hu₁I, hu₁_eq⟩ := hv₁_mem.1.2
  have hu₂_lt_u₁ : u₂ < u₁ := by
    by_cases hv₂0 : v₂ = 0
    · have hu₂0 : u₂ = 0 := hsa hu₂I unitInterval.zero_mem (hu₂_eq.trans (by rw [hv₂0]; exact hchb.1.trans hcha.1.symm))
      have hu₁0 : u₁ ≠ 0 := fun h0 => by
        have : b.path.run v₁ = b.path.run 0 := hu₁_eq.symm.trans (by rw [h0]; exact hcha.1.trans hchb.1.symm)
        have hv10 := hsb hv₁_mem.1.1 unitInterval.zero_mem this
        linarith [hv₂_mem.1.1.1]
      exact lt_of_le_of_ne (hu₂0 ▸ hu₁I.1) (hu₂0 ▸ hu₁0.symm)
    · by_cases hv₁1 : v₁ = 1
      · have hu₁1 : u₁ = 1 := hsa hu₁I unitInterval.one_mem (hu₁_eq.trans (by rw [hv₁1]; exact hchb.2.1.trans hcha.2.1.symm))
        have hu₂1 : u₂ ≠ 1 := fun h1 => by
          have : b.path.run v₂ = b.path.run 1 := hu₂_eq.symm.trans (by rw [h1]; exact hcha.2.1.trans hchb.2.1.symm)
          have hv21 := hsb hv₂_mem.1.1 unitInterval.one_mem this
          linarith [hv₁_mem.1.1.2]
        exact lt_of_le_of_ne (hu₁1 ▸ hu₂I.2) (hu₁1 ▸ hu₂1)
      · have hv₂_oo : v₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv₂_mem.1.1.1 (Ne.symm hv₂0), hv₂_lt.trans hv₀.2⟩
        have hv₁_oo : v₁ ∈ Ioo (0 : ℝ) 1 := ⟨hv₀.1.trans hv₀_lt, lt_of_le_of_ne hv₁_mem.1.1.2 hv₁1⟩
        have hu₂_oo : u₂ ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu₂I.1 fun h0 => hv₂0 (hsb hv₂_mem.1.1 unitInterval.zero_mem
            (hu₂_eq.symm.trans (by rw [← h0]; exact hcha.1.trans hchb.1.symm))),
           lt_of_le_of_ne hu₂I.2 fun h1 => by
            have := hsb hv₂_mem.1.1 unitInterval.one_mem (hu₂_eq.symm.trans (by rw [h1]; exact hcha.2.1.trans hchb.2.1.symm))
            linarith [hv₂_oo.2]⟩
        have hu₁_oo : u₁ ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu₁I.1 fun h0 => by
            have := hsb hv₁_mem.1.1 unitInterval.zero_mem (hu₁_eq.symm.trans (by rw [← h0]; exact hcha.1.trans hchb.1.symm))
            linarith [hv₁_oo.1],
           lt_of_le_of_ne hu₁I.2 fun h1 => hv₁1 (hsb hv₁_mem.1.1 unitInterval.one_mem
            (hu₁_eq.symm.trans (by rw [h1]; exact hcha.2.1.trans hchb.2.1.symm)))⟩
        have hle := (hmono u₂ hu₂_oo u₁ hu₁_oo v₂ hv₂_oo v₁ hv₁_oo hu₂_eq hu₁_eq).2 (hv₂_lt.trans hv₀_lt).le
        refine lt_of_le_of_ne hle fun heq => ?_
        have := hsb hv₂_mem.1.1 hv₁_mem.1.1 (hu₂_eq.symm.trans (heq ▸ hu₁_eq))
        linarith
  -- Step 1: Pick rational `t₂ > 0` with `StrongMarkov.cl b t₂ ∈ Ioo v₂ v₁` (near `v₀`).
  obtain ⟨τ₂, hτ₂L, hcl_τ₂, -⟩ :=
    N4_6LandingDensity.exists_alive_time_of_run hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) ⟨hv₀.1.le, hv₀.2⟩
  have hcl_b_cont : Continuous (StrongMarkov.cl b) :=
    StrongMarkov.continuous_cl hgb hWb h0b hlb
  have hnhds_b : (StrongMarkov.cl b) ⁻¹' Ioo v₂ v₁ ∈ 𝓝 τ₂ :=
    (isOpen_Ioo.preimage hcl_b_cont).mem_nhds (by rw [hcl_τ₂]; exact ⟨hv₂_lt, hv₀_lt⟩)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage hcl_b_cont) τ₂
    (by rw [hcl_τ₂]; exact ⟨hv₂_lt, hv₀_lt⟩)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (show (τ₂ : ℝ) < (τ₂ : ℝ) + ε₂ / 2 by linarith)
  have hq₂_pos : 0 < (q₂ : ℝ) := lt_of_le_of_lt τ₂.coe_nonneg hq₂_gt
  let s₂ : ℝ≥0 := (q₂ : ℝ).toNNReal
  have hs₂_eq : (s₂ : ℝ) = (q₂ : ℝ) := Real.coe_toNNReal _ hq₂_pos.le
  have hs₂_pos : 0 < s₂ := by exact_mod_cast (hs₂_eq.symm ▸ hq₂_pos : (0 : ℝ) < s₂)
  have hcl_s₂_in : StrongMarkov.cl b s₂ ∈ Ioo v₂ v₁ := by
    apply hball₂
    rw [Metric.mem_ball, NNReal.dist_eq, hs₂_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Step 2: Pick rational `t₁ > 0` with `StrongMarkov.cl a t₁ ∈ Ioo u₂ u₁`.
  let u_mid : ℝ := (u₂ + u₁) / 2
  have hu_mid_Ioo : u_mid ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt hu₂I.1 (by dsimp [u_mid]; linarith), lt_of_lt_of_le (by dsimp [u_mid]; linarith) hu₁I.2⟩
  obtain ⟨τ₁, hτ₁L, hcl_τ₁, -⟩ :=
    N4_6LandingDensity.exists_alive_time_of_run hga hWa h0a (hla ▸ WithTop.zero_lt_top)
      ⟨hu_mid_Ioo.1.le, hu_mid_Ioo.2⟩
  have hcl_a_cont : Continuous (StrongMarkov.cl a) :=
    StrongMarkov.continuous_cl hga hWa h0a hla
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage hcl_a_cont) τ₁
    (by rw [hcl_τ₁]; exact ⟨by dsimp [u_mid]; linarith, by dsimp [u_mid]; linarith⟩)
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show (τ₁ : ℝ) < (τ₁ : ℝ) + ε₁ / 2 by linarith)
  have hq₁_pos : 0 < (q₁ : ℝ) := lt_of_le_of_lt τ₁.coe_nonneg hq₁_gt
  let s₁ : ℝ≥0 := (q₁ : ℝ).toNNReal
  have hs₁_eq : (s₁ : ℝ) = (q₁ : ℝ) := Real.coe_toNNReal _ hq₁_pos.le
  have hs₁_pos : 0 < s₁ := by exact_mod_cast (hs₁_eq.symm ▸ hq₁_pos : (0 : ℝ) < s₁)
  have hcl_s₁_in : StrongMarkov.cl a s₁ ∈ Ioo u₂ u₁ := by
    apply hball₁
    rw [Metric.mem_ball, NNReal.dist_eq, hs₁_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith
  -- Key disjointness 1: `a.η '' Ioi s₁` is disjoint from `a.η '' Icc 0 s₁ ∪ b.η '' Icc 0 s₂`!
  have hdisj_a_tail : Disjoint (a.η '' Ioi s₁) (a.η '' Icc 0 s₁ ∪ b.η '' Icc 0 s₂) := by
    rw [Set.disjoint_left]
    rintro z ⟨r, hr, rfl⟩ (⟨r', hr', heq⟩ | ⟨r', hr', heq⟩)
    · have : r' = r := heta_inj_a heq
      exact (hr'.2.trans_lt hr).ne this
    · -- `a.η r = b.η r'` with `s₁ < r` and `r' ≤ s₂`, hence `u₂ < cl a s₁ < cl a r` and `cl b r' ≤ cl b s₂ < v₁`!
      have hru := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := r))
      have hrv := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := r'))
      have heq_run : a.path.run (StrongMarkov.cl a r) = b.path.run (StrongMarkov.cl b r') :=
        hru.trans ((congrArg pt heq.symm).trans hrv.symm)
      have hcl_r_gt : u₂ < StrongMarkov.cl a r := hcl_s₁_in.1.trans (hcl_strict_a hr)
      have hcl_r'_le : StrongMarkov.cl b r' ≤ StrongMarkov.cl b s₂ := StrongMarkov.cl_mono b hr'.2
      have hcl_r'_lt_v₁ : StrongMarkov.cl b r' < v₁ := hcl_r'_le.trans_lt hcl_s₂_in.2
      have hcl_r'_le_v₂ : StrongMarkov.cl b r' ≤ v₂ := by
        by_contra hgt
        exact hbub_off (StrongMarkov.cl b r') ⟨not_le.1 hgt, hcl_r'_lt_v₁⟩
          ⟨StrongMarkov.cl a r, StrongMarkov.cl_mem a r, heq_run⟩
      -- If `r' = 0`, then `a.η r = b.η 0 = 0`, impossible since `r > s₁ > 0` so `a.η r ∈ H`!
      have hr'_pos : 0 < r' := by
        by_contra hle
        have hr'0 : r' = 0 := le_antisymm (not_lt.1 hle) zero_le
        have hmemH := eta_mem_H_of_pos hga hWa h0a hla hsa hcha hinta (hs₁_pos.trans hr)
        have hcl0 : StrongMarkov.cl b 0 = 0 := by
          have : StrongMarkov.cl b 0 ≤ StrongMarkov.cl b s₂ := StrongMarkov.cl_mono b zero_le
          have h0b_eq := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := 0))
          by_contra hne0
          have hpos0 : 0 < StrongMarkov.cl b 0 := lt_of_le_of_ne (StrongMarkov.cl_mem b 0).1 (Ne.symm hne0)
          have hlt1 : StrongMarkov.cl b 0 < 1 := this.trans_lt (hcl_s₂_in.2.trans_le hv₁_mem.1.1.2)
          have := hintb ⟨hpos0, hlt1⟩
          rw [h0b_eq] at this
          have h0im : (b.η 0).im = 0 := by
            have := hgb.1.2.1; rw [h0b] at this; simp [this]
          exact lt_irrefl 0 (h0im ▸ this)
        rw [hr'0, hcl0, show b.path.run 0 = b.path.start from rfl, hchb.1] at heq_run
        rw [hru] at heq_run
        have : a.η r = 0 := OnePoint.coe_injective heq_run
        change 0 < (a.η r).im at hmemH
        rw [this, Complex.zero_im] at hmemH
        exact lt_irrefl 0 hmemH
      have hcl_r_lt1 : StrongMarkov.cl a r < 1 :=
        lt_of_le_of_ne (StrongMarkov.cl_mem a r).2 fun h1 => by
          rw [h1, show a.path.run 1 = a.path.finish from rfl, hcha.2.1] at hru
          exact OnePoint.coe_ne_infty _ hru.symm
      have hcl_r'_pos : 0 < StrongMarkov.cl b r' :=
        (StrongMarkov.cl_mem b 0).1.trans_lt (hcl_strict_b hr'_pos)
      have hv₂_oo : v₂ ∈ Ioo (0 : ℝ) 1 := ⟨hcl_r'_pos.trans_le hcl_r'_le_v₂, hv₂_lt.trans hv₀.2⟩
      have hu₂_oo : u₂ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hu₂I.1 fun h0 => by
          have := hsb hv₂_mem.1.1 unitInterval.zero_mem (hu₂_eq.symm.trans (by rw [← h0]; exact hcha.1.trans hchb.1.symm))
          linarith [hv₂_oo.1],
         hu₂_lt_u₁.trans_le hu₁I.2⟩
      have hle_u := (hmono (StrongMarkov.cl a r) ⟨hu₂I.1.trans_lt hcl_r_gt, hcl_r_lt1⟩ u₂ hu₂_oo
        (StrongMarkov.cl b r') ⟨hcl_r'_pos, hcl_r'_lt_v₁.trans_le hv₁_mem.1.1.2⟩ v₂ hv₂_oo
        heq_run hu₂_eq).2 hcl_r'_le_v₂
      linarith
  -- Same argument shows `a.η s₁ ∉ b.η '' Icc 0 s₂` and `b.η s₂ ∉ a.η '' Icc 0 s₁`.
  have ha_off : a.η s₁ ∉ b.η '' Icc 0 s₂ := by
    rintro ⟨r', hr', heq⟩
    have hru := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := s₁))
    have hrv := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := r'))
    have heq_run : a.path.run (StrongMarkov.cl a s₁) = b.path.run (StrongMarkov.cl b r') :=
      hru.trans ((congrArg pt heq.symm).trans hrv.symm)
    have hcl_r'_lt_v₁ : StrongMarkov.cl b r' < v₁ := (StrongMarkov.cl_mono b hr'.2).trans_lt hcl_s₂_in.2
    have hcl_r'_le_v₂ : StrongMarkov.cl b r' ≤ v₂ := by
      by_contra hgt
      exact hbub_off (StrongMarkov.cl b r') ⟨not_le.1 hgt, hcl_r'_lt_v₁⟩
        ⟨StrongMarkov.cl a s₁, StrongMarkov.cl_mem a s₁, heq_run⟩
    have hr'_pos : 0 < r' := by
      by_contra hle
      have hr'0 : r' = 0 := le_antisymm (not_lt.1 hle) zero_le
      have hmemH := eta_mem_H_of_pos hga hWa h0a hla hsa hcha hinta hs₁_pos
      have h0im : (b.η 0).im = 0 := by have := hgb.1.2.1; rw [h0b] at this; simp [this]
      rw [hr'0] at heq
      change 0 < (a.η s₁).im at hmemH
      rw [← heq, h0im] at hmemH
      exact lt_irrefl 0 hmemH
    have hcl_r'_pos : 0 < StrongMarkov.cl b r' :=
      (StrongMarkov.cl_mem b 0).1.trans_lt (hcl_strict_b hr'_pos)
    have hv₂_oo : v₂ ∈ Ioo (0 : ℝ) 1 := ⟨hcl_r'_pos.trans_le hcl_r'_le_v₂, hv₂_lt.trans hv₀.2⟩
    have hu₂_oo : u₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hu₂I.1 fun h0 => by
        have := hsb hv₂_mem.1.1 unitInterval.zero_mem (hu₂_eq.symm.trans (by rw [← h0]; exact hcha.1.trans hchb.1.symm))
        linarith [hv₂_oo.1],
       hu₂_lt_u₁.trans_le hu₁I.2⟩
    have hle_u := (hmono (StrongMarkov.cl a s₁) ⟨hu₂I.1.trans_lt hcl_s₁_in.1, hcl_s₁_in.2.trans_le hu₁I.2⟩
      u₂ hu₂_oo (StrongMarkov.cl b r') ⟨hcl_r'_pos, hcl_r'_lt_v₁.trans_le hv₁_mem.1.1.2⟩ v₂ hv₂_oo
      heq_run hu₂_eq).2 hcl_r'_le_v₂
    linarith [hcl_s₁_in.1]
  have hb_off : b.η s₂ ∉ a.η '' Icc 0 s₁ := by
    rintro ⟨r, -, heq⟩
    have hru := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := r))
    have hrv := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := s₂))
    exact hbub_off (StrongMarkov.cl b s₂) hcl_s₂_in
      ⟨StrongMarkov.cl a r, StrongMarkov.cl_mem a r, hru.trans ((congrArg pt heq).trans hrv.symm)⟩
  -- Hence `a.η '' Ioi s₁ ⊆ activeDomain a.η s₁ b.η s₂`, so `a.η s₁ ∈ closure (activeDomain ...)`.
  have ha_tail_sub : a.η '' Ioi s₁ ⊆ activeDomain a.η s₁ b.η s₂ := by
    refine subset_unboundedPart_of_preconnected ?_ (isPreconnected_Ioi.image a.η hca_eta.continuousOn)
      (not_isBounded_eta_Ioi hga hla s₁)
    rintro z ⟨r, hr, rfl⟩
    exact ⟨eta_mem_H_of_pos hga hWa h0a hla hsa hcha hinta (hs₁_pos.trans hr),
      Set.disjoint_left.1 hdisj_a_tail ⟨r, hr, rfl⟩⟩
  have ha_cl : a.η s₁ ∈ closure (activeDomain a.η s₁ b.η s₂) := by
    have hlim : Tendsto a.η (𝓝[Ioi s₁] s₁) (𝓝 (a.η s₁)) :=
      hca_eta.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (𝓝[Ioi s₁] s₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact mem_closure_iff_seq_limit.2 ⟨fun n => s₁ + ⟨1 / ((n : ℝ) + 1), by positivity⟩,
        fun n => lt_add_of_pos_right s₁ (by exact_mod_cast (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)),
        by
          have h1 : Tendsto (fun n : ℕ => (s₁ : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((s₁ : ℝ) + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at h1
          exact NNReal.tendsto_coe.1 h1⟩
    exact mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr => ha_tail_sub ⟨r, hr, rfl⟩)
  -- For `b.η s₂`: split on whether `v₁ = 1` (then `b.η '' Ioi s₂` goes straight to `∞` avoiding `a[0,s₁] ∪ b[0,s₂]`)
  -- or `v₁ < 1` (then `b.η '' Ioc s₂ σ₁ ∪ a.η '' Ioi s₁` connects `b.η s₂` to `∞` inside `activeDomain`)!
  have hb_cl : b.η s₂ ∈ closure (activeDomain a.η s₁ b.η s₂) := by
    by_cases hv₁1 : v₁ = 1
    · have hb_tail_sub : b.η '' Ioi s₂ ⊆ activeDomain a.η s₁ b.η s₂ := by
        refine subset_unboundedPart_of_preconnected ?_ (isPreconnected_Ioi.image b.η hcb_eta.continuousOn)
          (not_isBounded_eta_Ioi hgb hlb s₂)
        rintro z ⟨r, hr, rfl⟩
        refine ⟨eta_mem_H_of_pos hgb hWb h0b hlb hsb hchb hintb (hs₂_pos.trans hr), ?_⟩
        rintro (⟨r', -, heq⟩ | ⟨r', hr', heq⟩)
        · have hru := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := r'))
          have hrv := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := r))
          have hcl_lt1 : StrongMarkov.cl b r < 1 :=
            lt_of_le_of_ne (StrongMarkov.cl_mem b r).2 fun h1 => by
              rw [h1, show b.path.run 1 = b.path.finish from rfl, hchb.2.1] at hrv
              exact OnePoint.coe_ne_infty _ hrv.symm
          exact hbub_off (StrongMarkov.cl b r) ⟨hcl_s₂_in.1.trans (hcl_strict_b hr), hv₁1 ▸ hcl_lt1⟩
            ⟨StrongMarkov.cl a r', StrongMarkov.cl_mem a r', hru.trans ((congrArg pt heq).trans hrv.symm)⟩
        · exact (hr'.2.trans_lt hr).ne (heta_inj_b heq)
      have hlim : Tendsto b.η (𝓝[Ioi s₂] s₂) (𝓝 (b.η s₂)) :=
        hcb_eta.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hne : (𝓝[Ioi s₂] s₂).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        exact mem_closure_iff_seq_limit.2 ⟨fun n => s₂ + ⟨1 / ((n : ℝ) + 1), by positivity⟩,
          fun n => lt_add_of_pos_right s₂ (by exact_mod_cast (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)),
          by
            have h1 : Tendsto (fun n : ℕ => (s₂ : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((s₂ : ℝ) + 0)) :=
              tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
            rw [add_zero] at h1
            exact NNReal.tendsto_coe.1 h1⟩
      exact mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr => hb_tail_sub ⟨r, hr, rfl⟩)
    · -- `v₁ < 1`: retrieve alive times `σ_b > s₂` with `cl b σ_b = v₁` and `σ_a > s₁` with `cl a σ_a = u₁`,
      -- where `b.η σ_b = a.η σ_a`!
      have hv₁_lt1 : v₁ < 1 := lt_of_le_of_ne hv₁_mem.1.1.2 hv₁1
      obtain ⟨σ_b, -, hcl_σb, -⟩ :=
        N4_6LandingDensity.exists_alive_time_of_run hgb hWb h0b (hlb ▸ WithTop.zero_lt_top)
          ⟨hv₁_mem.1.1.1, hv₁_lt1⟩
      have hu₁_lt1 : u₁ < 1 := lt_of_le_of_ne hu₁I.2 fun h1 =>
        hv₁1 (hsb hv₁_mem.1.1 unitInterval.one_mem (hu₁_eq.symm.trans (by rw [h1]; exact hcha.2.1.trans hchb.2.1.symm)))
      obtain ⟨σ_a, -, hcl_σa, -⟩ :=
        N4_6LandingDensity.exists_alive_time_of_run hga hWa h0a (hla ▸ WithTop.zero_lt_top)
          ⟨hu₁I.1, hu₁_lt1⟩
      have hs₂_lt_σb : s₂ < σ_b := by
        by_contra hge
        have : v₁ ≤ StrongMarkov.cl b s₂ := hcl_σb ▸ StrongMarkov.cl_mono b (not_lt.1 hge)
        linarith [hcl_s₂_in.2]
      have hs₁_lt_σa : s₁ < σ_a := by
        by_contra hge
        have : u₁ ≤ StrongMarkov.cl a s₁ := hcl_σa ▸ StrongMarkov.cl_mono a (not_lt.1 hge)
        linarith [hcl_s₁_in.2]
      have hmeet : b.η σ_b = a.η σ_a := by
        have h1 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := σ_b))
        have h2 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := σ_a))
        rw [hcl_σb] at h1; rw [hcl_σa] at h2
        exact OnePoint.coe_injective (h1.symm.trans (hu₁_eq.symm.trans h2))
      let S_bridge : Set ℂ := b.η '' Ioc s₂ σ_b ∪ a.η '' Ioi s₁
      have hS_sub : S_bridge ⊆ QuantumZipper.H \ (a.η '' Icc 0 s₁ ∪ b.η '' Icc 0 s₂) := by
        rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · refine ⟨eta_mem_H_of_pos hgb hWb h0b hlb hsb hchb hintb (hs₂_pos.trans hr.1), ?_⟩
          rintro (⟨r', hr', heq⟩ | ⟨r', hr', heq⟩)
          · by_cases hrσ : r = σ_b
            · rw [hrσ, hmeet] at heq
              exact (hr'.2.trans_lt hs₁_lt_σa).ne (heta_inj_a heq)
            · have hr_lt : r < σ_b := lt_of_le_of_ne hr.2 hrσ
              have hru := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := r'))
              have hrv := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := r))
              exact hbub_off (StrongMarkov.cl b r)
                ⟨hcl_s₂_in.1.trans (hcl_strict_b hr.1), hcl_σb ▸ hcl_strict_b hr_lt⟩
                ⟨StrongMarkov.cl a r', StrongMarkov.cl_mem a r', hru.trans ((congrArg pt heq).trans hrv.symm)⟩
          · exact (hr'.2.trans_lt hr.1).ne (heta_inj_b heq)
        · exact ⟨eta_mem_H_of_pos hga hWa h0a hla hsa hcha hinta (hs₁_pos.trans hr),
            Set.disjoint_left.1 hdisj_a_tail ⟨r, hr, rfl⟩⟩
      have hS_conn : IsPreconnected S_bridge :=
        IsPreconnected.union' ⟨b.η σ_b, ⟨σ_b, ⟨hs₂_lt_σb, le_rfl⟩, rfl⟩, ⟨σ_a, hs₁_lt_σa, hmeet.symm⟩⟩
          (isPreconnected_Ioc.image b.η hcb_eta.continuousOn)
          (isPreconnected_Ioi.image a.η hca_eta.continuousOn)
      have hS_unb : ¬ Bornology.IsBounded S_bridge := fun hb =>
        not_isBounded_eta_Ioi hga hla s₁ (hb.subset subset_union_right)
      have hS_act : S_bridge ⊆ activeDomain a.η s₁ b.η s₂ :=
        subset_unboundedPart_of_preconnected hS_sub hS_conn hS_unb
      have hlim : Tendsto b.η (𝓝[Ioc s₂ σ_b] s₂) (𝓝 (b.η s₂)) :=
        hcb_eta.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hne : (𝓝[Ioc s₂ σ_b] s₂).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        refine mem_closure_iff_seq_limit.2
          ⟨fun n => s₂ + ⟨min ((σ_b : ℝ) - s₂) (1 / ((n : ℝ) + 1)),
              le_min (sub_nonneg.2 hs₂_lt_σb.le) (by positivity)⟩,
            fun n => ⟨lt_add_of_pos_right s₂ (by
                exact_mod_cast lt_min (sub_pos.2 hs₂_lt_σb) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)),
              by
                rw [← NNReal.coe_le_coe]
                change (s₂ : ℝ) + min ((σ_b : ℝ) - s₂) (1 / ((n : ℝ) + 1)) ≤ σ_b
                linarith [min_le_left ((σ_b : ℝ) - s₂) (1 / ((n : ℝ) + 1))]⟩,
            by
              refine NNReal.tendsto_coe.1 ?_
              have hle_t : Tendsto (fun n : ℕ => (s₂ : ℝ) + min ((σ_b : ℝ) - s₂) (1 / ((n : ℝ) + 1)))
                  atTop (𝓝 ((s₂ : ℝ) + 0)) := by
                refine tendsto_const_nhds.add (squeeze_zero (fun n => le_min (sub_nonneg.2 hs₂_lt_σb.le) (by positivity))
                  (fun n => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat)
              rwa [add_zero] at hle_t⟩
      exact mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun r hr =>
        hS_act (Or.inl ⟨r, hr, rfl⟩))
  have hb_tip_off : pt (b.η s₂) ∉ a.path.trace := by
    rw [← run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := s₂))]
    exact hbub_off _ hcl_s₂_in
  exact ⟨(q₁, q₂), ⟨hq₁_pos, hq₂_pos,
    eta_mem_H_of_pos hga hWa h0a hla hsa hcha hinta hs₁_pos,
    eta_mem_H_of_pos hgb hWb h0b hlb hsb hchb hintb hs₂_pos,
    ha_off, hb_off, ha_cl, hb_cl⟩, hb_tip_off⟩

/-! ### Simultaneous two-tip conformal chart from `ActiveCapSep` via `Supp7.exists_retChart` -/

/-- For ANY simple generated stages `(a, b)` with `ActiveCapSep a b t₁ t₂`, invoking
`Supp7.exists_retChart` on BOTH tips yields the canonical mapping-out function
`φ = ConformalImage.mapOut (Restart.fillH (Restart.prefixSet a.η s₁ b.η s₂))`,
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
    let g := ConformalImage.mapOut (Restart.fillH (Restart.prefixSet a.η s₁ b.η s₂))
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
  have hca : Continuous a.η := hga.1.1
  have hcb : Continuous b.η := hgb.1.1
  have h0a_eta : a.η 0 = 0 := by have := hga.1.2.1; rw [h0a] at this; exact this
  have h0b_eta : b.η 0 = 0 := by have := hgb.1.2.1; rw [h0b] at this; exact this
  have h0a_im : (a.η 0).im = 0 := by rw [h0a_eta]; rfl
  have h0b_im : (b.η 0).im = 0 := by rw [h0b_eta]; rfl
  have hHa : MapsTo a.η (Icc 0 s₁) QuantumZipper.Hbar := fun t _ =>
    hga.2.1 t (hla ▸ le_top)
  have hHb : MapsTo b.η (Icc 0 s₂) QuantumZipper.Hbar := fun t _ =>
    hgb.2.1 t (hlb ▸ le_top)
  -- Injectivity of `a.η` and `b.η` on `[0, sᵢ]` (same `hcap` strict monotonicity).
  have hne_b : ∀ t < s₂, b.η t ≠ b.η s₂ := fun t ht heq => by
    have hcl_eq : StrongMarkov.cl b t = StrongMarkov.cl b s₂ := by
      have h1 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := t))
      have h2 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := s₂))
      exact hsb (StrongMarkov.cl_mem b t) (StrongMarkov.cl_mem b s₂) (h1.trans ((congrArg pt heq).trans h2.symm))
    have hconst : ∀ s ∈ Icc t s₂, b.η s = b.η t := fun s hs => by
      have hcs : StrongMarkov.cl b s = StrongMarkov.cl b t :=
        le_antisymm (hcl_eq ▸ StrongMarkov.cl_mono b hs.2) (StrongMarkov.cl_mono b hs.1)
      have h1 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := s))
      have h2 := run_cl_eq_pt_eta_alive hgb hWb h0b (hlb ▸ WithTop.zero_lt_top) (hlb ▸ ENNReal.coe_lt_top (x := t))
      rw [hcs] at h1
      exact OnePoint.coe_injective (h1.symm.trans h2)
    have hU : b.η '' Icc 0 s₂ = b.η '' Icc 0 t := by
      refine subset_antisymm ?_ (image_mono (Icc_subset_Icc_right ht.le))
      rintro z ⟨s, hs, rfl⟩
      by_cases hst : s ≤ t
      · exact ⟨s, ⟨hs.1, hst⟩, rfl⟩
      · exact ⟨t, ⟨zero_le, le_rfl⟩, (hconst s ⟨le_of_not_ge hst, hs.2⟩).symm⟩
    have hcap1 := hgb.1.2.2 t (hlb ▸ ENNReal.coe_lt_top)
    have hcap2 := hgb.1.2.2 s₂ (hlb ▸ ENNReal.coe_lt_top)
    rw [hU] at hcap2
    have : (t : ℝ) = (s₂ : ℝ) := by linarith
    exact ht.ne (NNReal.coe_injective this)
  have hne_a : ∀ t < s₁, a.η t ≠ a.η s₁ := fun t ht heq => by
    have hcl_eq : StrongMarkov.cl a t = StrongMarkov.cl a s₁ := by
      have h1 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := t))
      have h2 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := s₁))
      exact hsa (StrongMarkov.cl_mem a t) (StrongMarkov.cl_mem a s₁) (h1.trans ((congrArg pt heq).trans h2.symm))
    have hconst : ∀ s ∈ Icc t s₁, a.η s = a.η t := fun s hs => by
      have hcs : StrongMarkov.cl a s = StrongMarkov.cl a t :=
        le_antisymm (hcl_eq ▸ StrongMarkov.cl_mono a hs.2) (StrongMarkov.cl_mono a hs.1)
      have h1 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := s))
      have h2 := run_cl_eq_pt_eta_alive hga hWa h0a (hla ▸ WithTop.zero_lt_top) (hla ▸ ENNReal.coe_lt_top (x := t))
      rw [hcs] at h1
      exact OnePoint.coe_injective (h1.symm.trans h2)
    have hU : a.η '' Icc 0 s₁ = a.η '' Icc 0 t := by
      refine subset_antisymm ?_ (image_mono (Icc_subset_Icc_right ht.le))
      rintro z ⟨s, hs, rfl⟩
      by_cases hst : s ≤ t
      · exact ⟨s, ⟨hs.1, hst⟩, rfl⟩
      · exact ⟨t, ⟨zero_le, le_rfl⟩, (hconst s ⟨le_of_not_ge hst, hs.2⟩).symm⟩
    have hcap1 := hga.1.2.2 t (hla ▸ ENNReal.coe_lt_top)
    have hcap2 := hga.1.2.2 s₁ (hla ▸ ENNReal.coe_lt_top)
    rw [hU] at hcap2
    have : (t : ℝ) = (s₁ : ℝ) := by linarith
    exact ht.ne (NNReal.coe_injective this)
  -- Invoke `Supp7.exists_retChart` for tip 2 (`b.η s₂`) AND tip 1 (`a.η s₁`, by symmetry)!
  obtain ⟨u₂, hu₂_lim, hcharts₂⟩ := Supp7.exists_retChart hca.continuousOn hcb.continuousOn
    hHa hHb h0a_im h0b_im hbH hb_off hne_b hb_cl
  obtain ⟨u₁, hu₁_lim', hcharts₁⟩ := Supp7.exists_retChart hcb.continuousOn hca.continuousOn
    hHb hHa h0b_im h0a_im haH ha_off hne_a (by rwa [activeDomain_comm])
  have hu₁_lim : Tendsto g (𝓝[D] (a.η s₁)) (𝓝 (u₁ : ℂ)) := by
    simpa only [g, D, activeDomain_comm, fillH_prefixSet_comm] using hu₁_lim'
  -- Canonical continuous derivative argument lift from `isCanonicalDerivLog_canonDerivLog`.
  have hB := RLC.G8Det.Late.isHPHull_jointHull hca hcb h0a_eta h0b_eta s₁ s₂
  have hlog := RLC.G8Det.Late.isCanonicalDerivLog_canonDerivLog hB
  have hdom_eq : D = QuantumZipper.H \ Restart.fillH (Restart.prefixSet a.η s₁ b.η s₂) :=
    RLC.G8Det.Late.domain_eq hca hcb s₁ s₂
  let lift : ℂ → ℝ := fun z => (RLC.G8Det.Late.canonDerivLog (Restart.fillH (Restart.prefixSet a.η s₁ b.η s₂)) z).im
  have hlift_cont : ContinuousOn lift D := by
    rw [hdom_eq]
    exact Complex.continuous_im.comp_continuousOn hlog.1.1.continuousOn
  have hlift_g : ∀ z ∈ D, deriv g z = (‖deriv g z‖ : ℂ) * Complex.exp (Complex.I * (lift z : ℂ)) := by
    intro z hz
    rw [hdom_eq] at hz
    rw [← hlog.1.2 z hz]
    exact RLC.G8Det.Late.exp_eq_norm_mul_exp_im _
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
    change 0 < (w + (u₂ : ℂ)).im
    simpa using hw
  have hg_ψ : ∀ w ∈ QuantumZipper.H, g (ψ w) = w := fun w hw => by
    have h1 := hC₂.fwd_inv (w - (u₂ : ℂ)) (hsubH w hw)
    exact sub_left_injective h1
  have hψ_g : ∀ z ∈ D, ψ (g z) = z := fun z hz => by
    simpa [ψ] using hC₂.inv_fwd z (by rwa [Supp7.activeDomain_retPath h0b_im])
  have hψ_not : ∀ w ∉ QuantumZipper.H, ψ w ∉ D := fun w hw => by
    have hnot : w - (u₂ : ℂ) ∉ QuantumZipper.H := fun h => hw (by
      change 0 < (w - (u₂ : ℂ)).im at h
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
    rw [← hψ_g _ h1, hg1]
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
      simpa using (hψ₁_cont _ hu₁_bar).mono QuantumZipper.H_subset_Hbar
    have heq := tendsto_nhds_unique (hl1.congr' (eventually_mem_nhdsWithin.mono hψ_eq_ψ₁_H)) hl2
    exact heq.trans (hC₁.inv_zero h0a_im)
  -- Since `a.η s₁ ≠ b.η s₂` (as `a.η s₁ ∉ b.η '' Icc 0 s₂`), we get `u₁ ≠ u₂`!
  have hu12 : u₁ ≠ u₂ := fun heq => by
    have : a.η s₁ = b.η s₂ := hψ_u₁.symm.trans ((congrArg (fun r : ℝ => ψ (r : ℂ)) heq).trans hψ_u₂)
    exact ha_off ⟨s₂, ⟨zero_le, le_rfl⟩, this.symm⟩
  exact ⟨u₁, u₂, ψ, lift, hu12, hu₁_lim, hu₂_lim, hψ_cont, hψ_bij, hg_ψ, hψ_g, hψ_not,
    hψ_u₁, hψ_u₂, hlift_cont, hlift_g⟩

end IGBlueprint.Lib.N27_4
