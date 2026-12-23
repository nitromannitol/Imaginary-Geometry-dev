import IGBlueprint.Lib.N29_14FinOne
import IGBlueprint.Lib.N9_3FinBetween

/-!
# Node 29.14: a disjoint ray crosses the lens in its interior

`crossing`: the crossing of the lens of a simple ray by a second ray, point by point. `apart_of_trace`: if the crossing
meets the real line only at the origin, the two rays are disjoint. `middle_of`: if the two rays are disjoint, the
crossing is a simple chord which stays in the open half-plane.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_14Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Geo

variable {a c : PlaneRay} {p : Seed} {θ φ : ℝ} {l : Lens}

theorem pt_value {q : Sph} (h : q ≠ pole) : pt (value q) = q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

/-- The curve `C` of the closed half-plane is the line of the ray `c` in the chart of the lens `l`. -/
structure Crossing (l : Lens) (c : PlaneRay) (C : Curve) : Prop where
  zero : C.run 0 = pt 0
  one : C.run 1 = pole
  mid : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ z ∈ closure H \ {0}, C.run u = pt z ∧ ∃ t, l.liftMap z = c.tipLog t
  simple : C.Simple
  all : ∀ t, ∃ u ∈ Ioo (0 : ℝ) 1, ∃ z ∈ closure H \ {0}, C.run u = pt z ∧ l.liftMap z = c.tipLog t

/-- **The crossing of the lens of a simple ray.** -/
theorem crossing (hA : Solo a) (hP : Pair p θ φ a c)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) :
    Crossing l c (l.transit p φ c.sequence) := by
  obtain ⟨t₀, t₁, χ, T⟩ := hP.trip hl
  set C : Curve := l.transit p φ c.sequence with hC
  have hrun : ∀ u ∈ Ioo (0 : ℝ) 1, C.run u = pt (value (C.run u)) := fun u hu => by
    refine (pt_value fun he => (T.trav.mem u hu).2 ?_).symm
    show value (C.run u) = 0
    rw [he]; rfl
  have hcC : Continuous C.run := N17_2Window.continuous_run C
  have h0 : C.run 0 = pt 0 := by
    have h1 : Tendsto (fun u => pt (value (C.run u))) (𝓝[>] 0) (𝓝 (pt 0)) := by
      have h2 := T.trav.path 0 ⟨le_rfl, zero_lt_one⟩
      unfold ContinuousWithinAt at h2
      rw [T.trav.start] at h2
      have h3 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 1] 0 := by
        rw [nhdsWithin_Ico_eq_nhdsGE zero_lt_one]; exact nhdsWithin_mono _ Ioi_subset_Ici_self
      exact (OnePoint.continuous_coe.tendsto _).comp (h2.mono_left h3)
    refine tendsto_nhds_unique (hcC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (h1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with u hu
    exact (hrun u hu).symm
  have h1 : C.run 1 = pole := by
    have h1 : Tendsto (fun u => pt (value (C.run u))) (𝓝[<] 1) (𝓝 pole) := by
      have h2 : Tendsto (fun u => value (C.run u)) (𝓝[<] 1) (Bornology.cobounded ℂ) :=
        tendsto_norm_atTop_iff_cobounded.1 T.trav.far
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h2
      exact OnePoint.tendsto_coe_infty.comp h2
    refine tendsto_nhds_unique (hcC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (h1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with u hu
    exact (hrun u hu).symm
  have hlift : ∀ u ∈ Ioo (0 : ℝ) 1, l.liftMap (value (C.run u)) = c.tipLog (N29_5Fin.lt (χ u)) := fun u hu => by
    rw [← T.pos]; exact T.trav.lift u hu
  have hinj : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, C.run u = C.run v → u = v := by
    intro u hu v hv he
    have h2 := hP.new.line.inj ((hlift u hu).symm.trans ((congrArg (fun q => l.liftMap (value q)) he).trans (hlift v hv)))
    exact le_antisymm ((T.time_le hu hv).1 h2.le) ((T.time_le hv hu).1 h2.ge)
  have hne : ∀ u ∈ Ioo (0 : ℝ) 1, C.run u ≠ pt 0 ∧ C.run u ≠ pole := fun u hu => by
    rw [hrun u hu]
    exact ⟨fun h => (T.trav.mem u hu).2 (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩
  refine ⟨h0, h1, fun u hu => ⟨_, T.trav.mem u hu, hrun u hu, _, hlift u hu⟩, ?_, fun t => ?_⟩
  · intro u hu v hv he
    rcases Icc_cases hu with rfl | rfl | hu' <;> rcases Icc_cases hv with rfl | rfl | hv'
    · rfl
    · rw [h0, h1] at he; exact absurd he (OnePoint.coe_ne_infty _)
    · rw [h0] at he; exact absurd he.symm (hne v hv').1
    · rw [h0, h1] at he; exact absurd he.symm (OnePoint.coe_ne_infty _)
    · rfl
    · rw [h1] at he; exact absurd he.symm (hne v hv').2
    · rw [h0] at he; exact absurd he (hne u hu').1
    · rw [h1] at he; exact absurd he (hne u hu').2
    · exact hinj u hu' v hv' he
  · obtain ⟨u, hu, hut⟩ := T.ex_time (hA.times hl T t)
    exact ⟨u, hu, _, T.trav.mem u hu, hrun u hu, by rw [← hut]; exact hlift u hu⟩

/-- Two rays without a common point. -/
def Apart (a c : PlaneRay) : Prop := ∀ s t, a.η s ≠ c.η t

/-- **A crossing which avoids the walls comes from a disjoint ray.** -/
theorem apart_of_trace (hA : Solo a) (hP : Pair p θ φ a c)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hr : (l.transit p φ c.sequence).realTrace ⊆ {0}) : Apart a c := by
  intro s t he
  obtain ⟨u, hu, z, hz, hrun, hL⟩ := (crossing hA hP hl).all t
  have hok := (exists_cellmap hA.fine p θ hl).1
  rcases real_cases hz with h | ⟨x, rfl, hx⟩
  · have h1 : l.liftMap z ∈ Gap a.tipLog (deck 1 ∘ a.tipLog) := by rw [← hA.dom hl]; exact hok.maps h
    have h2 := (bijOn_gap hA.fine.line hA.below).mapsTo h1
    rw [← slit_eq hA.fine, hL, hP.new.exp, ← he] at h2
    exact h2 (Or.inr ⟨s, rfl⟩)
  · have h1 : x ∈ (l.transit p φ c.sequence).realTrace :=
      ⟨u, Ioo_subset_Icc_self hu, hrun⟩
    have h2 : x = 0 := hr h1
    rcases hx with hx | hx
    · exact hx.ne' h2
    · exact hx.ne h2

/-- **The crossing of a disjoint ray stays in the open half-plane.** -/
theorem middle_of (hA : Solo a) (hP : Pair p θ φ a c)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) (hD : Apart a c) :
    Middle (l.transit p φ c.sequence) := by
  have K := crossing hA hP hl
  obtain ⟨-, τ, σ, M⟩ := exists_cellmap hA.fine p θ hl
  have hopen : (l.transit p φ c.sequence).openTrace ⊆ half := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, hrun, t, hL⟩ := K.mid u hu
    rw [hrun]
    rcases real_cases hz with h | ⟨x, rfl, hx | hx⟩
    · exact ⟨z, h, rfl⟩
    · rw [M.wall.right x hx] at hL
      exact absurd (eta_of_exp (m := 0) (n := 0) hA.fine hP.new (by rw [deck_zero', deck_zero']; exact hL)) (hD _ _)
    · rw [M.wall.left x hx] at hL
      exact absurd (eta_of_exp (m := 1) (n := 0) hA.fine hP.new (by rw [deck_zero']; exact hL)) (hD _ _)
  refine ⟨⟨K.zero, K.one, ?_⟩, K.simple, hopen⟩
  rintro _ ⟨u, hu, rfl⟩
  rcases Icc_cases hu with rfl | rfl | hu'
  · rw [K.zero]; exact N4_5.pt_mem_closure_half (by simp)
  · rw [K.one]; exact N4_5.pole_mem_closure_half
  · exact subset_closure (hopen ⟨u, hu', rfl⟩)

/-- The points of the half-plane on the crossing are the points on the line. -/
theorem trace_iff (hA : Solo a) (hP : Pair p θ φ a c)
    (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1)) {z : ℂ} (hz : z ∈ H) :
    pt z ∈ (l.transit p φ c.sequence).trace ↔ l.liftMap z ∈ range c.tipLog := by
  have K := crossing hA hP hl
  have hok := (exists_cellmap hA.fine p θ hl).1
  have hz0 : z ∈ closure H \ {0} := ⟨subset_closure hz, fun h => by
    have h1 : 0 < z.im := hz
    rw [mem_singleton_iff.1 h] at h1; exact lt_irrefl _ h1⟩
  constructor
  · rintro ⟨u, hu, he⟩
    rcases Icc_cases hu with rfl | rfl | hu'
    · rw [K.zero] at he; exact absurd (OnePoint.coe_injective he).symm hz0.2
    · rw [K.one] at he; exact absurd he.symm (OnePoint.coe_ne_infty _)
    · obtain ⟨w, -, hrun, t, hL⟩ := K.mid u hu'
      rw [hrun] at he
      rw [← OnePoint.coe_injective he, hL]; exact ⟨t, rfl⟩
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu, w, hw, hrun, hL⟩ := K.all t
    rw [hok.inj hz0 hw (ht.symm.trans hL.symm)]
    exact ⟨u, Ioo_subset_Icc_self hu, hrun⟩

end IGBlueprint.Lib.N29_14Fin
