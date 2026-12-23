import IGBlueprint.Lib.N37_4FinGeqRie
import IGBlueprint.Lib.N37_4FinGeqTau

/-!
# Node 37.4: the chart of an index at a late time

`Late`: at the time `s` the ray is fresh, the coordinates at `s` and at `T` are near, and the tail of the ray is near the root (`exists_late`). For an
index `i` at a late time the values of `i.χ` are values of the view or points of the tail (`chi_split`), the base goes to the past (`chi_real`),
and the tail runs in the inner cap (`chi_tail`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (F J ext Hull hull_trace)
open IGBlueprint.Lib.N27_1Fin (CapChart hat hat_up isOpen_H kcap S0)
open IGBlueprint.Lib.N27_3Fin (Hp f_punc phys_ext phys_injOn)
open IGBlueprint.Lib.N28_2P3 (seat opn)

variable {e : PlaneRay} {T S : ℝ} {v : SlitView} {C : Window} {ρ : ℝ} {i : Chx}

/-- **A late time.** -/
structure Late (e : PlaneRay) (T r R ε ε' s : ℝ) : Prop where
  fr : Frsh e T s
  near : ∀ x ∈ ext (e.trace T), x ∈ ext (e.trace s) → ‖co r e s x‖ ≤ R → ‖co r e T x - co r e s x‖ < ε
  tail : ∀ y ∈ Ioc s T, ‖co r e s (e.η y)‖ < ε'

theorem exists_late (hv : AtRay v C e T S) (r R : ℝ) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ s₀ < T, ∀ s ∈ Ioo s₀ T, Late e T r R ε ε' s := by
  obtain ⟨s₁, h1, k1⟩ := fresh_near hv.lt.le hv.geo hv.ord.2.1 hv.free
  obtain ⟨s₂, h2, k2⟩ := co_near hv.geoT r R hε
  obtain ⟨s₃, h3, k3⟩ := co_tail hv.geoT r hε'
  refine ⟨max s₁ (max s₂ s₃), max_lt h1 (max_lt h2 h3), fun s hs => ?_⟩
  have h4 : s₁ < s := (le_max_left _ _).trans_lt hs.1
  have h5 : s₂ < s := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs.1
  have h6 : s₃ < s := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs.1
  have hF : Frsh e T s := ⟨hs.2, hv.geoT, fun w hw => k1 w ⟨h4.trans hw.1, hw.2⟩, fun w hw => (hv.ord.2.2 w (hw.trans hv.lt.le)).1⟩
  exact ⟨hF, k2 s ⟨h5, hs.2⟩, k3 s ⟨h6, hs.2⟩ hF⟩

section Chart

variable (hi : i.Ok) (hg : e.geometricTo T) (hs : (i.s : ℝ) ≤ T) (hp : ∀ w ∈ Hi, i.g w ≠ seat i.r)
include hi hg hs hp

omit hg hs in
theorem chi_hp {z : ℂ} (hz : z ∈ H) : i.g z ∈ Hp (opn ρ i.r i.E e i.s) :=
  ⟨by show i.g z ∈ H; unfold Chx.g; rw [hat_up hz]; exact hi.chart.maps hz, hp z (Or.inl hz)⟩

theorem chi_ext {z : ℂ} (hz : z ∈ H) : i.χ ρ e z ∈ ext (e.trace i.s) ∧ co i.r e i.s (i.χ ρ e z) = i.g z :=
  ⟨phys_ext (hull_trace hg hs) (o := opn ρ i.r i.E e i.s) one_pos (chi_hp hi hp hz), phys_co hg hs (chi_hp hi hp hz)⟩

omit hs hp in
theorem chi_real (hs : (i.s : ℝ) ≤ T) {z : ℂ} (hz : z ∈ Hi) (h0 : z.im = 0) : i.χ ρ e z ∈ e.trace i.s := by
  have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have h2 : z.re ∈ Ioo (-1 : ℝ) 1 := by
    rcases hz with h | h
    · exact absurd h0 h.ne'
    · exact abs_lt.1 h.2
  have h3 : i.g z = ((i.g z).re : ℂ) := by
    have := hi.chart.hat_real h2
    unfold Chx.g; rwa [← h1] at this
  show F _ ((opn ρ i.r i.E e i.s).f (i.g z)) ∈ _
  rw [h3]
  exact (hull_trace hg hs).F_circle (N24_1Fin.norm_f_real (o := opn ρ i.r i.E e i.s) one_pos _)

theorem chi_cont : ContinuousOn (i.χ ρ e) Hi := by
  have hz1 : 0 < (opn ρ i.r i.E e i.s).z.im := one_pos
  have h1 : ContinuousOn i.g Hi := fun z hz => (hi.chart.analyticAt (hi_S0 hz)).continuousAt.continuousWithinAt
  have h2 : ∀ z ∈ Hi, 0 ≤ (i.g z).im := fun z hz => by
    rcases hz with h | h
    · exact (chi_hp (e := e) (ρ := ρ) hi hp h).1.le
    · have h3 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h.1)
      have := hi.chart.hat_real (abs_lt.1 h.2)
      rw [← h3] at this
      unfold Chx.g; rw [this, Complex.ofReal_im]
  refine (hull_trace hg hs).F_cont.comp ((N24_1Fin.continuousOn_f hz1).comp h1 h2) fun z hz => ?_
  have h3 : (opn ρ i.r i.E e i.s).f (i.g z) ≠ 0 := fun h => by
    have h4 := N24_1Fin.inv_f hz1 (h2 z hz)
    have h5 : (opn ρ i.r i.E e i.s).f (opn ρ i.r i.E e i.s).z = 0 := N24_1Fin.f_center
    rw [h, ← h5, N24_1Fin.inv_f hz1 hz1.le] at h4
    exact hp z hz h4.symm
  refine ⟨?_, h3⟩
  rcases (h2 z hz).eq_or_lt with h | h
  · have h4 : i.g z = ((i.g z).re : ℂ) := Complex.ext rfl (by simpa using h.symm)
    rw [h4, mem_closedBall_zero_iff]
    exact (N24_1Fin.norm_f_real hz1 _).le
  · have h4 : (opn ρ i.r i.E e i.s).f (i.g z) ∈ ball (0 : ℂ) 1 := N24_1Fin.f_mem_D hz1 h
    exact ball_subset_closedBall h4

theorem chi_inj : InjOn (i.χ ρ e) H := fun z hz w hw h => by
  have h1 := (chi_ext (ρ := ρ) hi hg hs hp hz).2
  rw [h, (chi_ext (ρ := ρ) hi hg hs hp hw).2] at h1
  unfold Chx.g at h1
  rw [hat_up hz, hat_up hw] at h1
  exact (hi.chart.inj hw hz h1).symm

theorem chi_diff : DifferentiableOn ℂ (i.χ ρ e) H := by
  have hz1 : 0 < (opn ρ i.r i.E e i.s).z.im := one_pos
  have h1 : DifferentiableOn ℂ i.g H := hi.chart.diff.congr fun z hz => hat_up hz
  have h2 : DifferentiableOn ℂ (opn ρ i.r i.E e i.s).f H := fun w hw => by
    have h3 : w - star (opn ρ i.r i.E e i.s).z ≠ 0 := fun h => by
      have h4 := congrArg Complex.im h
      have h5 : 0 < w.im := hw
      simp at h4; linarith
    unfold Opening.f
    have h4 : DifferentiableAt ℂ (fun w : ℂ => (opn ρ i.r i.E e i.s).poleImage * (w - (opn ρ i.r i.E e i.s).z)) w := by fun_prop
    exact (h4.div (differentiableAt_id.sub_const _) h3).differentiableWithinAt
  exact (hull_trace hg hs).F_diff.comp (h2.comp h1 fun z hz => (chi_hp (e := e) (ρ := ρ) hi hp hz).1)
    fun z hz => f_punc hz1 (chi_hp hi hp hz)

omit hi hp in
/-- **The tail runs near the root.** -/
theorem chi_tail {R ε ε' ε₀ : ℝ} (hL : Late e T i.r R ε ε' i.s)
    (hr : ∀ p ∈ H, ‖p‖ < ε' → ∃ u ∈ kcap i.h i.a₁, ‖u‖ ≤ ε₀ ∧ i.g u = p) {y : ℝ} (hy : y ∈ Ioc (i.s : ℝ) T) :
    ∃ u ∈ kcap i.h i.a₁, ‖u‖ ≤ ε₀ ∧ e.η y = i.χ ρ e u := by
  have h1 := (hL.fr.tail hy).1
  obtain ⟨u, hu, hu', he⟩ := hr _ (co_f (r := i.r) hg hs h1).2 (hL.tail y hy)
  refine ⟨u, hu, hu', ?_⟩
  show _ = N27_1Fin.phys (e.trace i.s) (opn ρ i.r i.E e i.s) (i.g u)
  rw [he, co_phys hg hs h1]

/-- **The values of the chart.** -/
theorem chi_split {c h a M R ε ε' : ℝ} {Ω Q : Set ℂ} (hv : AtRay v C e T S) (hF : Frame v e T i.r c Ω Q i.m i.k h a M R) (hΩ : Ω ⊆ H)
    (hL : Late e T i.r R ε ε' i.s) (hεM : ε ≤ M) {z : ℂ} (hz : z ∈ H) :
    i.χ ρ e z ∈ e.η '' Ioc (i.s : ℝ) T ∨ (i.χ ρ e z ∈ localCoord v.f '' Ω ∧ ‖co i.r e T (i.χ ρ e z) - i.g z‖ < ε) := by
  obtain ⟨h1, h2⟩ := chi_ext (ρ := ρ) hi hg hs hp hz
  rcases hL.fr.ext_step h1 with h3 | h3
  · right
    have h4 := hL.near _ h3 h1 (by rw [h2]; exact hF.bdd z (Or.inl hz))
    rw [h2] at h4
    refine ⟨?_, h4⟩
    obtain ⟨y, hy, he⟩ := hF.room z (Or.inl hz) _ (co_f (r := i.r) hg le_rfl h3).2 (h4.trans_le hεM)
    exact ⟨y, hy, co_inj hg le_rfl (hv.off (hΩ hy)) h3 he⟩
  · exact Or.inl h3

end Chart

end IGBlueprint.Lib.N37_4Fin
