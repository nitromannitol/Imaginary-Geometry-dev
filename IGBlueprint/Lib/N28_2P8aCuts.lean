import IGBlueprint.Lib.N28_2P8aBase
import IGBlueprint.Lib.N28_2FinLocal

/-!
# Node 28.2, piece P8a: the cuts at one contact

`AheadOf`, `MatchedOfRides`, `ExistsFrame`: the exact statements of pieces P8c, P8d, P8e. `Cuts`: the arcs of the two helpers
as arcs of the conical ray; charts of the ray are charts of the helper. `step_end`: the end of the step.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC)

namespace IGBlueprint.Lib.N28_2P8a

/-- Piece P8c, `N28_2P8.ahead_of`. -/
def AheadOf : Prop :=
  ∀ {a : Passage} {u t S τ : ℝ}, IsPath a → PastLoop a u t S → τ ∈ Ico t S →
    (∃ᶠ v in 𝓝[>] τ, a.pos v ∈ a.earlier τ) → ∀ {D : Set ℂ}, IsOpen D → ∀ {u₀ : ℂ} {N : Nest}, N.valid → ∀ {e : Side}
    {χ : ℂ → ℂ}, Lands D (a.earlier τ) u₀ N e a.pos τ χ →
    ∃ y ∈ Ico u t, a.pos y = a.pos τ ∧ Ahead D (a.earlier τ) u₀ N e a.pos τ χ a.pos y

/-- Piece P8d, `N28_2P8.matched_of_rides`. -/
def MatchedOfRides (k : ℝ) : Prop :=
  ∀ {a c : Passage}, IsPath a → IsPath c → ∀ {N : Nest}, N.valid → ∀ {χ : ℂ → ℂ},
    InjOn χ (closure (points N.outer.inside)) → ∀ {d : Curve} {τ τ' ω ω' s s' v : ℝ}, Rides N χ d a.pos τ τ' →
    Rides N χ d c.pos ω ω' → Icc ω ω' ⊆ c.I → τ ≤ s → s < s' → Icc τ s' ⊆ a.I →
    InjOn a.pos (Icc τ s') → (∀ r ∈ Icc τ s', ∃ w ∈ closure (points N.inner.inside),
      w ∉ value '' N.inner.edge.trace ∧ a.pos r = χ w) → ω ≤ v → v ∈ c.I → InjOn c.pos (Icc ω v) →
    a.pos s = c.pos v → a.matchedIn c k s v → a.matchedOut c k s v

/-- Piece P8e, `N28_2P8.exists_frame`. -/
def ExistsFrame : Prop :=
  ∀ {a c₀ c : Passage}, IsPath a → IsPath c₀ → IsPath c → ∀ {V : Window} {u t S s y : ℝ},
    Contact a u t S s y → a.pos s ∈ points V → ∀ {y₀ y₁ : ℝ} {σ : ℝ → ℝ}, y ∈ Ioo y₀ y₁ →
    Follows a c₀ y₀ y₁ σ → ∀ {z₀ z₁ : ℂ}, Seeded c₀ z₀ → Seeded c z₁ → z₀ ≠ a.pos s → z₁ ≠ a.pos s →
    ∀ {r₀ v : ℝ} {ω : ℝ → ℝ}, r₀ < s → Icc r₀ s ⊆ a.I → ContinuousOn ω (Icc r₀ s) →
    StrictMonoOn ω (Icc r₀ s) → (∀ r ∈ Icc r₀ s, c.pos (ω r) = a.pos r) → ω s = v → c.fresh v →
    ∃ D₀ ∈ regions, Bornology.IsBounded D₀ ∧ closure D₀ ⊆ points V ∧ ∃ p₀ p₁ q₀ q₁ : ℚ, Frm D₀ c₀ c p₀ p₁ q₀ q₁ ∧
      ∃ y₀' ∈ Ioo y₀ y, ∃ y₁' ∈ Ioo y y₁, ∃ r₀' ∈ Ioo r₀ s, σ y₀' = p₀ ∧ σ y₁' = p₁ ∧ ω r₀' = q₀ ∧ v < q₁ ∧ y₁' < r₀' ∧
        (t < s → t < r₀') ∧ c₀.pos p₁ ∉ c.pos '' Icc q₀ v ∧
        ∃ s' ∈ Ioc r₀' s, ∃ y' ∈ Ioo y₀' y₁', y' ∈ Ico u t ∧ a.pos s' = a.pos y' ∧
          (∀ r ∈ Ioo r₀' s', a.pos r ∉ a.pos '' Icc y₀' y₁') ∧
          ((∃ r < s, ∀ w ∈ Ioo r s, a.pos w ∉ a.pos '' Icc u t) → s' = s) ∧ (s = t → s' = s)

/-! ### The cut arcs of the two helpers are arcs of the conical ray -/

/-- The cuts: `c₀` follows `a` on `[y₀, y₁]` with the clock `σ`, `c` follows `a` on `[r₀, s]` with the clock `ω`. -/
structure Cuts (a c₀ c : Passage) (σ ω : ℝ → ℝ) (y₀ y₁ r₀ s : ℝ) : Prop where
  lt : y₀ < y₁
  gap : y₁ < r₀
  lt' : r₀ < s
  σc : ContinuousOn σ (Icc y₀ y₁)
  σm : StrictMonoOn σ (Icc y₀ y₁)
  σp : ∀ r ∈ Icc y₀ y₁, c₀.pos (σ r) = a.pos r
  ωc : ContinuousOn ω (Icc r₀ s)
  ωm : StrictMonoOn ω (Icc r₀ s)
  ωp : ∀ r ∈ Icc r₀ s, c.pos (ω r) = a.pos r
  mem : Icc y₀ s ⊆ a.I

variable {a c₀ c : Passage} {σ ω : ℝ → ℝ} {y₀ y₁ r₀ s : ℝ} {D : Set ℂ} {x : ℂ} {N : Nest} {e : Side} {χ : ℂ → ℂ}
  {τ y δ s' : ℝ}

/-- The wall of the frame up to the time `ω τ`. -/
def wallOf (c₀ c : Passage) (σ ω : ℝ → ℝ) (y₀ y₁ r₀ τ : ℝ) : Set ℂ :=
  c₀.pos '' Ioc (σ y₀) (σ y₁) ∪ c.pos '' Ioc (ω r₀) (ω τ)

theorem Cuts.wall_eq (C : Cuts a c₀ c σ ω y₀ y₁ r₀ s) (hτ : τ ∈ Ioc r₀ s) :
    wallOf c₀ c σ ω y₀ y₁ r₀ τ = a.pos '' Ioc y₀ y₁ ∪ a.pos '' Ioc r₀ τ := by
  unfold wallOf
  rw [(image_clock C.σc C.σm C.σp le_rfl C.lt.le le_rfl).1, (image_clock C.ωc C.ωm C.ωp le_rfl hτ.1.le hτ.2).1]

theorem Cuts.arcs_sub (C : Cuts a c₀ c σ ω y₀ y₁ r₀ s) (hτ : τ ∈ Ioc r₀ s) (h0 : y₀ < y - δ) (h1 : y + δ ≤ y₁)
    (h2 : r₀ < s' - δ) : arcs a y s' δ τ ⊆ wallOf c₀ c σ ω y₀ y₁ r₀ τ := by
  rw [C.wall_eq hτ]
  exact union_subset_union (image_mono fun r hr => ⟨h0.trans_le hr.1, hr.2.trans h1⟩)
    (image_mono fun r hr => ⟨h2.trans_le hr.1, hr.2⟩)

theorem Cuts.wall_sub (C : Cuts a c₀ c σ ω y₀ y₁ r₀ s) (hτ : τ ∈ Ioc r₀ s) :
    wallOf c₀ c σ ω y₀ y₁ r₀ τ ⊆ a.earlier τ := by
  have h1 := C.lt; have h2 := C.gap; have h3 := hτ.1; have h4 := hτ.2
  rw [C.wall_eq hτ]
  rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact subset_closure ⟨r, ⟨C.mem ⟨hr.1.le, by linarith [hr.2]⟩, show r ≤ τ by linarith [hr.2]⟩, rfl⟩
  · exact subset_closure ⟨r, ⟨C.mem ⟨by linarith [hr.1], by linarith [hr.2]⟩, hr.2⟩, rfl⟩

/-- **A chart of the conical ray before `s` is a chart of the helper.** -/
theorem Cuts.lands (C : Cuts a c₀ c σ ω y₀ y₁ r₀ s) (hτ : τ ∈ Ioo r₀ s) (h0 : y₀ < y - δ) (h1 : y + δ ≤ y₁)
    (h2 : r₀ < s' - δ) (hL : Lands D (a.earlier τ) x N e a.pos τ χ)
    (hcell : cellOf D (a.earlier τ) x = cellOf D (arcs a y s' δ τ) x) (hw : ∀ z ∈ N.outer.flat, χ z ∈ arcs a y s' δ τ) :
    Lands D (wallOf c₀ c σ ω y₀ y₁ r₀ τ) x N e c.pos (ω τ) χ := by
  have hτ' := Ioo_subset_Ioc_self hτ
  have h3 := C.arcs_sub hτ' h0 h1 h2
  exact lands_transfer hL (cell_between h3 (C.wall_sub hτ') hcell) (fun z hz => h3 (hw z hz)) C.ωc C.ωm C.ωp hτ

/-- **A chart of the conical ray at `s` with the loop ahead is such a chart of the helper.** -/
theorem Cuts.ahead (C : Cuts a c₀ c σ ω y₀ y₁ r₀ s) (hδ : 0 < δ) (h0 : y₀ < y - δ) (h1 : y + δ ≤ y₁)
    (h2 : r₀ < s - δ) (hA : Ahead D (a.earlier s) x N e a.pos s χ a.pos y)
    (hcell : cellOf D (a.earlier s) x = cellOf D (arcs a y s δ s) x) (hw : ∀ z ∈ N.outer.flat, χ z ∈ arcs a y s δ s) :
    Ahead D (wallOf c₀ c σ ω y₀ y₁ r₀ s) x N e c.pos (ω s) χ c₀.pos (σ y) := by
  have hs : s ∈ Ioc r₀ s := ⟨C.lt', le_rfl⟩
  have h3 := C.arcs_sub hs h0 h1 h2
  exact ahead_transfer hA (cell_between h3 (C.wall_sub hs) hcell) (fun z hz => h3 (hw z hz)) C.lt' C.ωc C.ωm C.ωp
    ⟨by linarith, by linarith⟩ C.σc C.σm C.σp

theorem exists_delta {A B r ε : ℝ} (h1 : A < y) (h2 : y < B) (h3 : r < s) (hε : 0 < ε) :
    ∃ δ > 0, A < y - δ ∧ y + δ ≤ B ∧ r < s - δ ∧ δ ≤ ε := by
  refine ⟨min (min ((y - A) / 2) (B - y)) (min ((s - r) / 2) ε), lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) hε), ?_, ?_, ?_, ?_⟩
  · have := (min_le_left (min ((y - A) / 2) (B - y)) (min ((s - r) / 2) ε)).trans (min_le_left _ _); linarith
  · have := (min_le_left (min ((y - A) / 2) (B - y)) (min ((s - r) / 2) ε)).trans (min_le_right _ _); linarith
  · have := (min_le_right (min ((y - A) / 2) (B - y)) (min ((s - r) / 2) ε)).trans (min_le_left _ _); linarith
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- **The end of the step**: both rays are read from one field in one chart. -/
theorem step_end {k : ℝ} (hk : flowing k) (hM : MatchedOfRides k) {O V : Window} (hOV : O ≤ V) {h : Fld O} {g : Fld V}
    (hg : restrictField O g = h) (pa : IsPath a) (pc : IsPath c) (hN : N.valid) {W : Set ℂ} (hDO : D ⊆ points O)
    (hL : Lands D W x N e a.pos τ χ) {α : ℂ → ℝ} (hα : Lift H χ α) {τ₁ τ₂ ν S η v : ℝ}
    (h1 : LandRead k N e χ α h a.pos τ τ₁) (h2 : LandRead k N e χ α g c.pos ν τ₂) (hν : Icc ν τ₂ ⊆ c.I) (hτ : τ ≤ s)
    (hS : s < S) (hi : InjOn a.pos (Icc τ S)) (hη : 0 < η) (hc : ∀ r ∈ Icc τ (s + η), r ∈ a.I ∧
      ∃ w ∈ closure (points N.inner.inside), w ∉ value '' N.inner.edge.trace ∧ a.pos r = χ w) (hνv : ν ≤ v)
    (hvI : v ∈ c.I) (hci : InjOn c.pos (Icc ν v)) (he : a.pos s = c.pos v) (hm : a.matchedIn c k s v) :
    a.matchedOut c k s v := by
  have hmaps : MapsTo χ H (points O) := fun z hz => by
    have h3 := connectedComponentIn_subset _ _ (hL.bij.mapsTo hz)
    exact hDO h3.1
  have h1' : LandRead k N e χ α g a.pos τ τ₁ := by
    obtain ⟨w, d, hw, hb, hr⟩ := h1
    rw [← hg, chart_field hOV hN hL.holo hL.bij.injOn hmaps hα] at hb hr
    exact ⟨w, d, hw, hb, hr⟩
  obtain ⟨d, r1, r2⟩ := N28_2P1.same_curve hk hN h1' h2
  have hs1 : s < min (s + η) S := lt_min (by linarith) hS
  have hsub : Icc τ (min (s + η) S) ⊆ Icc τ (s + η) := Icc_subset_Icc le_rfl (min_le_left _ _)
  exact hM pa pc hN hL.inj r1 r2 hν hτ hs1 (fun r hr => (hc r (hsub hr)).1)
    (hi.mono (Icc_subset_Icc le_rfl (min_le_right _ _))) (fun r hr => (hc r (hsub hr)).2) hνv hvI hci he hm

end IGBlueprint.Lib.N28_2P8a
