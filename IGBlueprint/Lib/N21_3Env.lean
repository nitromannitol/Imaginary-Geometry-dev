import IGBlueprint.Lib.MathlibAll

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

/-! # Node 21.3: Borel versions of functions continuous on a set, and finite nets

* `exists_measurable_eqOn`: on a metric space with its Borel σ-algebra, a function that is
  sequentially continuous along a set `S` at every point of `S` agrees on `S` with a Borel
  function. It is the upper envelope `x ↦ inf_n sup {φ y | y ∈ S, d(y,x) < 1/(n+1)}`; each
  supremum is lower semicontinuous. `S` need not be measurable.
* `eventually_forall_exists_dist_lt`: increasing sets inside a compact set whose union is dense in
  it eventually form `ε`-nets of it. -/

namespace IGBlueprint.Lib.N21_3

section Env

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The local suprema of `φ` along `S`. -/
def locSup (S : Set X) (φ : X → ℝ) (n : ℕ) (x : X) : EReal :=
  ⨆ y ∈ {y | y ∈ S ∧ dist y x < 1 / ((n : ℝ) + 1)}, (φ y : EReal)

theorem lowerSemicontinuous_locSup (S : Set X) (φ : X → ℝ) (n : ℕ) :
    LowerSemicontinuous (locSup S φ n) := by
  intro x a ha
  obtain ⟨y, ⟨hyS, hyx⟩, hay⟩ := lt_biSup_iff.1 ha
  have hr : 0 < 1 / ((n : ℝ) + 1) - dist y x := sub_pos.2 hyx
  filter_upwards [ball_mem_nhds x hr] with x' hx'
  refine lt_of_lt_of_le hay (le_biSup (f := fun y => (φ y : EReal)) ⟨hyS, ?_⟩)
  rw [mem_ball] at hx'
  have := dist_triangle y x x'
  rw [dist_comm x x'] at this
  linarith

theorem measurable_locSup (S : Set X) (φ : X → ℝ) (n : ℕ) : Measurable (locSup S φ n) :=
  (lowerSemicontinuous_locSup S φ n).measurable

/-- **A Borel function agreeing with a function sequentially continuous along `S`.** -/
theorem exists_measurable_eqOn_real {S : Set X} {φ : X → ℝ}
    (hφ : ∀ x ∈ S, ∀ L : ℕ → X, (∀ n, L n ∈ S) → Tendsto L atTop (𝓝 x) →
      Tendsto (fun n => φ (L n)) atTop (𝓝 (φ x))) :
    ∃ ψ : X → ℝ, Measurable ψ ∧ ∀ x ∈ S, ψ x = φ x := by
  set u : X → EReal := fun x => ⨅ n, locSup S φ n x with hu
  have hum : Measurable u := Measurable.iInf fun n => measurable_locSup S φ n
  refine ⟨fun x => (u x).toReal, hum.ereal_toReal, fun x hx => ?_⟩
  have hge : ∀ n, (φ x : EReal) ≤ locSup S φ n x := fun n =>
    le_biSup (f := fun y => (φ y : EReal)) ⟨hx, by rw [dist_self]; positivity⟩
  have hle : u x ≤ φ x := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hcn : ∀ n : ℕ, ∃ y, (y ∈ S ∧ dist y x < 1 / ((n : ℝ) + 1)) ∧ (c : EReal) < φ y :=
      fun n =>
      lt_biSup_iff.1 (hc2.trans_le (iInf_le (fun n => locSup S φ n x) n))
    choose L hL hLc using hcn
    have hLt : Tendsto L atTop (𝓝 x) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
        (fun n => (hL n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have hlim := hφ x hx L (fun n => (hL n).1) hLt
    have hcφ : ∀ n, c < φ (L n) := fun n => EReal.coe_lt_coe_iff.1 (hLc n)
    have : c ≤ φ x := ge_of_tendsto hlim (Eventually.of_forall fun n => (hcφ n).le)
    exact absurd (EReal.coe_lt_coe_iff.1 hc1) (not_lt.2 this)
  have heq : u x = φ x := le_antisymm hle (le_iInf hge)
  show (u x).toReal = φ x
  rw [heq, EReal.toReal_coe]

/-- **The complex version.** -/
theorem exists_measurable_eqOn {S : Set X} {φ : X → ℂ}
    (hφ : ∀ x ∈ S, ∀ L : ℕ → X, (∀ n, L n ∈ S) → Tendsto L atTop (𝓝 x) →
      Tendsto (fun n => φ (L n)) atTop (𝓝 (φ x))) :
    ∃ ψ : X → ℂ, Measurable ψ ∧ ∀ x ∈ S, ψ x = φ x := by
  obtain ⟨a, ha, hae⟩ := exists_measurable_eqOn_real (S := S) (φ := fun x => (φ x).re)
    fun x hx L hL hLt => (Complex.continuous_re.tendsto _).comp (hφ x hx L hL hLt)
  obtain ⟨b, hb, hbe⟩ := exists_measurable_eqOn_real (S := S) (φ := fun x => (φ x).im)
    fun x hx L hL hLt => (Complex.continuous_im.tendsto _).comp (hφ x hx L hL hLt)
  refine ⟨fun x => (a x : ℂ) + (b x : ℂ) * Complex.I,
    (Complex.measurable_ofReal.comp ha).add
      ((Complex.measurable_ofReal.comp hb).mul_const _), fun x hx => ?_⟩
  simp only [hae x hx, hbe x hx]
  exact Complex.re_add_im (φ x)

end Env

section Net

variable {Y : Type*} [MetricSpace Y]

/-- **Increasing dense subsets of a compact set are eventually `ε`-nets.** -/
theorem eventually_forall_exists_dist_lt {K : Set Y} (hK : IsCompact K) {D : ℕ → Set Y}
    (hD : Monotone D) (hdense : K ⊆ closure (⋃ n, D n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ K, ∃ z ∈ D n, dist y z < ε := by
  set U : ℕ → Set Y := fun n => ⋃ z ∈ D n, ball z ε with hU
  have hUo : ∀ n, IsOpen (U n) := fun n => isOpen_biUnion fun z _ => isOpen_ball
  have hcov : K ⊆ ⋃ n, U n := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.1 (hdense hy) ε hε
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨n, mem_biUnion hn (by rw [mem_ball]; exact hyz)⟩
  have hmono : Monotone U := fun m n hmn => biUnion_subset_biUnion_left (hD hmn)
  have hdir : Directed (· ⊆ ·) U := hmono.directed_le
  obtain ⟨N, hN⟩ := hK.elim_directed_cover U hUo hcov hdir
  filter_upwards [eventually_ge_atTop N] with n hn y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (biUnion_subset_biUnion_left (hD hn) (hN hy))
  exact ⟨z, hz, by rw [mem_ball] at hyz; exact hyz⟩

end Net

end IGBlueprint.Lib.N21_3
