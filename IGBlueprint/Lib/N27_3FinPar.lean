import IGBlueprint.Lib.N27_3FinAc
import IGBlueprint.Lib.N27_3FinPlc
import IGBlueprint.Lib.N27_3FinLd
import IGBlueprint.Lib.N27_3K2

/-!
# Node 27.3: the choice of the parameters at one record

`record_params`: at a record whose two tips open into one component of the region, and for a chart of this
component anchored at the two tips, there are numbers of turns, a scale, an observation window and rational
regions for both arcs, such that the field in the chart is absolutely continuous with respect to the gate.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N27_3K1 (Dom)

/-- The two roots of the reference gate. -/
def rts (s : ℝ) : Fin 2 → ℝ := ![0, s]

/-- The angles of the gate lines: the angles of the rays without the turns `m`. -/
def ang (θ : Fin 2 → ℝ) (m : Fin 2 → ℤ) (i : Fin 2) : ℝ := θ i - m i * (2 * π)

/-- The reference gate of two rays with angles `θ` and turns `m`. -/
def gte (k s : ℝ) (θ : Fin 2 → ℝ) (m : Fin 2 → ℤ) : GatePair := gateOf k 0 s (ang θ m 0) (ang θ m 1)

theorem ang_off (k : ℝ) (θ : Fin 2 → ℝ) (m : Fin 2 → ℤ) (i : Fin 2) :
    -(ang θ m i) * chi k = -θ i * chi k + m i * period k := by
  unfold ang period; ring

theorem gte_valid {k s : ℝ} (hs : s = 1 ∨ s = -1) (θ : Fin 2 → ℝ) (m : Fin 2 → ℤ) : (gte k s θ m).valid k :=
  gateOf_valid (by rcases hs with rfl | rfl <;> norm_num)

theorem gte_near {k s : ℝ} (hs : s = 1 ∨ s = -1) (θ : Fin 2 → ℝ) (m : Fin 2 → ℤ) (i : Fin 2) (t : ℝ)
    (ht : |t - rts s i| < 1 / 4) (h : t ≠ rts s i) : t ∉ (gte k s θ m).steps.changes ∧
      (gte k s θ m).steps.value t = (if t < rts s i then -lam k else lam k) + -(ang θ m i) * chi k := by
  obtain ⟨h1, h2⟩ := N27_3K3.gate_near (k := k) (α := ang θ m 0) (β := ang θ m 1) hs
  fin_cases i
  · exact h1 t ht h
  · exact h2 t ht h

/-- The observation windows at one scale: the conclusion of `exists_obs`. -/
def Obs (k s : ℝ) (j : ℕ) (Ob : ℕ → Window) : Prop :=
  (∀ n, points (Ob n) ⊆ H ∧ IsConnected (points (Ob n))) ∧
    (∀ L : Set ℂ, IsCompact L → (∀ w ∈ L, 0 < w.im ∨
      ∃ x : ℝ, w = x ∧ (|x| < 1 / ((j : ℝ) + 5) / 2 ∨ |x - s| < 1 / ((j : ℝ) + 5) / 2)) →
        ∃ n, L ∩ H ⊆ points (Ob n)) ∧
    ∀ (U V : Window) (f : ℂ → ℂ) (a g : ℂ → ℝ) (α β : ℝ) (μ : Measure (Fld U)), V ≤ U → Greenian V →
      Harmonic (points V) g → DifferentiableOn ℂ f H → InjOn f H → MapsTo f H (points V) → Lift H f a →
      (∀ t : ℝ, |t - 0| < 1 / ((j : ℝ) + 5) → (∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), f u ∉ L) ∧
        Tendsto (fun u => g (f u) - chi k * a u - heights k (-α * chi k) 0 u) (𝓝[H] (t : ℂ)) (𝓝 0)) →
      (∀ t : ℝ, |t - s| < 1 / ((j : ℝ) + 5) → (∀ L ⊆ points V, IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), f u ∉ L) ∧
        Tendsto (fun u => g (f u) - chi k * a u - heights k (-β * chi k) s u) (𝓝[H] (t : ℂ)) (𝓝 0)) →
      μ.map (restrictField V) = gffLaw V g →
      ∀ n, μ.map (coordField (Ob n) f a (chi k)) ≪
        (gateOf k 0 s α β).steps.law.map (restrictField (Ob n))

theorem rest_points {U : Window} {z : Fin 2 → ℂ} {r : Fin 2 → Rcd} (hr : ∀ i, (r i).2.geometricTo (r i).1) :
    points (rest U z r) = points U \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1)) :=
  (U.isOpen.sdiff ((N27_3K2.isClosed_hul (hr 0)).union (N27_3K2.isClosed_hul (hr 1)))).interior_eq

/-- **The parameters at one record.** -/
theorem record_params {k : ℝ} (hk : flowing k) {U : Window} (hUt : U ≠ ⊤) (hUg : Greenian U) {D : Set ℂ}
    (hDU : closure D ⊆ points U) {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {e : Fin 2 → PlaneRay} {V : Fin 2 → Window}
    (hVU : ∀ i, V i ≤ around U (z i)) (hDV : ∀ i, ∀ w ∈ closure D, w - z i ∈ points (V i)) {S₀ S₁ T : Fin 2 → ℝ}
    (hg : ∀ i, (e i).geometricTo (T i)) (h01 : ∀ i, S₀ i < S₁ i) (h1T : ∀ i, S₁ i ≤ T i)
    (hN : ∀ i, New (e i) (S₀ i)) (hc : ∀ i, Continuous (e i).η) {q : ℂ}
    (hP : Ported D z (fun i => (S₀ i, (e i).absolute (S₀ i))) q)
    (harc : ∀ i, ∀ u ∈ Ioc (S₀ i) (S₁ i),
      (e i).η u + z i ∈ chamber D z (fun i => (S₀ i, (e i).absolute (S₀ i))) q)
    {s : ℝ} {Φ : ℂ → ℂ} {a : ℂ → ℝ} (dΦ : DifferentiableOn ℂ Φ H)
    (hΦ : BijOn Φ H (chamber D z (fun i => (S₀ i, (e i).absolute (S₀ i))) q))
    (hA : ∀ i, Anchored Φ (z i) (S₀ i, (e i).absolute (S₀ i)) (rts s i)) (hL : Lift H Φ a)
    {μ : Measure (Fld U)} {g : ℂ → ℝ} (hgh : Harmonic (points (rest U z fun i => (S₀ i, (e i).absolute (S₀ i)))) g)
    (hμ : μ.map (restrictField (rest U z fun i => (S₀ i, (e i).absolute (S₀ i)))) =
      gffLaw (rest U z fun i => (S₀ i, (e i).absolute (S₀ i))) g)
    (hgt : ∀ i, tipOf (z i) (S₀ i, (e i).absolute (S₀ i)) ∉ closure (hul (z i.rev) (S₀ i.rev, (e i.rev).absolute
      (S₀ i.rev)) \ hul (z i) (S₀ i, (e i).absolute (S₀ i))) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Ioo (-δ) δ →
          Tendsto (fun u => g (N27_3Fin.bank (z i) (S₀ i, (e i).absolute (S₀ i)) u) -
            ownMean k (θ i) (z i) (S₀ i, (e i).absolute (S₀ i)) (N27_3Fin.bank (z i) (S₀ i, (e i).absolute (S₀ i)) u))
              (𝓝[H] (t : ℂ)) (𝓝 0))
    {Ob : ℕ → ℕ → Window} (hOb : ∀ j, Obs k s j (Ob j)) :
    ∃ m : Fin 2 → ℤ,
      (∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - rts s i| < ε →
        Tendsto (fun u => ownMean k (θ i) (z i) (S₀ i, (e i).absolute (S₀ i)) (Φ u) - chi k * a u -
          heights k (-θ i * chi k + m i * period k) (rts s i) u) (𝓝[H] (t : ℂ)) (𝓝 0)) ∧
      ∃ (j N : ℕ) (F₁ F₂ : Fin 2 → Rat3) (L : Fin 2 → Set ℂ),
        (∀ i, Place k U (V i) (e i) (S₀ i) (z i) Φ a (rts s i) (θ i) (m i) ((e i).η '' Icc (S₀ i) (S₁ i))
          (1 / ((j : ℝ) + 5) / 2) (F₁ i) (F₂ i) (L i)) ∧
        (∀ i, L i ∩ H ⊆ points (Ob j N)) ∧
        μ.map (coordField (Ob j N) Φ a (chi k)) ≪
          (gte k s θ m).steps.law.map (restrictField (Ob j N)) := by
  set r : Fin 2 → Rcd := fun i => (S₀ i, (e i).absolute (S₀ i)) with hr
  have h0T : ∀ i, S₀ i ≤ T i := fun i => (h01 i).le.trans (h1T i)
  have hrg : ∀ i, (r i).2.geometricTo (r i).1 := fun i => N27_3K1.rcd_geo (hg i) (h0T i)
  have hch : chamber D z r q ⊆ D \ (hul (z 0) (r 0) ∪ hul (z 1) (r 1)) := connectedComponentIn_subset _ _
  have hhul : ∀ i, hul (z i) (r i) ⊆ hul (z 0) (r 0) ∪ hul (z 1) (r 1) := fun i => by
    fin_cases i
    · exact subset_union_left
    · exact subset_union_right
  have hD : D ⊆ points U := subset_closure.trans hDU
  -- the places of the two arcs
  have hpl := fun i => exists_place (x := rts s i) hk (V := V i) hUt (hg i) (h0T i) (hN i) (hN i).X dΦ hΦ.injOn
    (fun u hu => hD (hch (hΦ.mapsTo hu)).1) (fun u hu h => (hch (hΦ.mapsTo hu)).2 (hhul i h)) (hA i) hL (by
      refine closure_minimal ?_ (isClosed_closure.preimage (continuous_id.add continuous_const) :
        IsClosed ((fun w : ℂ => w + z i) ⁻¹' closure D)) |>.trans fun w hw => ?_
      · rintro _ ⟨u, hu, rfl⟩
        show Φ (u + rts s i) - z i + z i ∈ closure D
        rw [sub_add_cancel]
        exact subset_closure (hch (hΦ.mapsTo ((N27_3K4.add_mem _).2 hu))).1
      · have := hDV i (w + z i) hw
        rwa [add_sub_cancel_right] at this) (hVU i) (θ i) (A := (e i).η '' Icc (S₀ i) (S₁ i))
    (isCompact_Icc.image (hc i)) ⟨S₀ i, ⟨le_rfl, (h01 i).le⟩, rfl⟩ (by
      rintro _ ⟨u, hu, rfl⟩
      rcases hu.1.eq_or_lt with h | h
      · left; rw [← h]
      · right; exact hΦ.surjOn (harc i u ⟨h, hu.2⟩))
  choose m hm hplace using hpl
  refine ⟨m, hm, ?_⟩
  -- the density of the mean near the two roots
  have hrest := rest_points (U := U) (z := z) hrg
  have hnear : ∀ i, ∃ ε' > 0, ∀ t : ℝ, |t - rts s i| < ε' →
      (∀ L ⊆ points (rest U z r), IsCompact L → ∀ᶠ u in 𝓝[H] (t : ℂ), Φ u ∉ L) ∧
      Tendsto (fun u => g (Φ u) - chi k * a u - heights k (-(ang θ m i) * chi k) (rts s i) u) (𝓝[H] (t : ℂ))
        (𝓝 0) := by
    intro i
    obtain ⟨δ', hδ', hlim⟩ := hgt i (fun h => hP.off i
      ((N27_3K2.isClosed_hul (z := z i.rev) (hrg i.rev)).closure_subset_iff.2 sdiff_subset h))
    obtain ⟨ε, hε, hh⟩ := hm i
    rw [ang_off]
    refine root_near (hrg i) (hA i) ?_ hδ' hlim hε hh
    rw [hrest]
    exact disjoint_left.2 fun w hw h => hw.2 (hhul i h)
  choose ε' hε' hnear using hnear
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min (hε' 0) (hε' 1))
  have hj5 : 1 / ((j : ℝ) + 5) < min (ε' 0) (ε' 1) :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj
  have hpos : 0 < 1 / ((j : ℝ) + 5) / 2 := by positivity
  choose F₁ F₂ L hPl using fun i => hplace i _ hpos
  obtain ⟨-, hcov, hac⟩ := hOb j
  obtain ⟨N, hNL⟩ := hcov (L 0 ∪ L 1) ((hPl 0).comp.union (hPl 1).comp) (by
    rintro w (hw | hw)
    · exact ((hPl 0).near w hw).imp id fun ⟨y, h1, h2⟩ => ⟨y, h1, Or.inl (by simpa [rts] using h2)⟩
    · exact ((hPl 1).near w hw).imp id fun ⟨y, h1, h2⟩ => ⟨y, h1, Or.inr (by simpa [rts] using h2)⟩)
  refine ⟨j, N, F₁, F₂, L, hPl, fun i w hw => hNL ⟨?_, hw.2⟩, ?_⟩
  · fin_cases i
    · exact Or.inl hw.1
    · exact Or.inr hw.1
  · have hRU : rest U z r ≤ U := fun w hw => by
      have h1 : w ∈ points (rest U z r) := hw
      rw [hrest] at h1; exact h1.1
    have hmaps : MapsTo Φ H (points (rest U z r)) := fun u hu => by
      rw [hrest]; exact ⟨hD (hch (hΦ.mapsTo hu)).1, (hch (hΦ.mapsTo hu)).2⟩
    refine hac U (rest U z r) Φ a g (ang θ m 0) (ang θ m 1) μ hRU
      ⟨⟨Φ Complex.I, hmaps (by show (0 : ℝ) < Complex.I.im; simp)⟩,
        InteractingSLE.GFF.zbAdmissible_mono hRU hUg.2⟩ hgh dΦ hΦ.injOn hmaps hL ?_ ?_ hμ N
    · exact fun t ht => hnear 0 t (ht.trans (hj5.trans_le (min_le_left _ _)))
    · exact fun t ht => hnear 1 t (ht.trans (hj5.trans_le (min_le_right _ _)))

end IGBlueprint.Lib.N27_3Fin
