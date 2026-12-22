import IGBlueprint.S25InteriorData
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1CutContinuity

/-! Node 27.1 (board draft, igc-c2), I-e step (e3): landing from decoded traces. `Curve`s are
reparametrisation classes, so the decoded landing condition is phrased through traces only. Once
the ray is fresh at `s`, the points it visits after `endTime i > s` are exactly the points of later
prefix traces that are not in the `i`-th prefix trace. So shrinking trace differences give
`Ray.lands`. The two trace descriptions (`hfront`, `hgeo`) are deterministic facts about consistent
continuous rays and are discharged separately. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

/-- Consistency forces each stopped ray to agree with the next one up to its own exit. -/
theorem step_of_consistent {V : ℕ → Window} {γ : Ray} (hc : Ray.consistent V γ) (n : ℕ) :
    (γ n).exitTime (V n) ≤ (γ (n + 1)).exitTime (V n) ∧
      ∀ r ≤ (γ n).exitTime (V n), (γ (n + 1)).η r = (γ n).η r := by
  obtain ⟨⟨h1, h2, -⟩, he⟩ := hc n
  set τ := (γ (n + 1)).exitTime (V n) with hτ
  have hη : ∀ r, (γ n).η r = (γ (n + 1)).η (min τ r) := fun r => by
    rw [← he]
    try rfl
  have hle : (γ n).exitTime (V n) ≤ τ := by
    by_contra hlt
    push_neg at hlt
    apply h1
    rw [hη, min_eq_left hlt.le]
    have h3 := h2 τ hlt
    rw [hη, min_self] at h3
    exact h3
  exact ⟨hle, fun r hr => by rw [hη r, min_eq_right (hr.trans hle)]⟩

/-- Consistency along increasing windows makes the end times monotone. -/
theorem exitTime_mono_of_consistent {V : ℕ → Window} {γ : Ray} (hc : Ray.consistent V γ)
    (hV : ∀ n, points (V n) ⊆ points (V (n + 1))) (n : ℕ) :
    (γ n).exitTime (V n) ≤ (γ (n + 1)).exitTime (V (n + 1)) := by
  have hstep := (step_of_consistent hc n).2
  obtain ⟨⟨-, h2, -⟩, -⟩ := hc n
  obtain ⟨⟨h1', -, -⟩, -⟩ := hc (n + 1)
  by_contra hlt
  push_neg at hlt
  apply h1'
  rw [hstep _ hlt.le]
  exact hV n (h2 _ hlt)

/-- `hmono` and `hstep` for the exhauster of a window, from consistency. -/
theorem mono_step_of_consistent {U : Window} {γ : Ray} (hex : Exhausts U (exhauster U))
    (hc : Ray.consistent (exhauster U) γ) :
    Monotone (Ray.endTime U γ) ∧
      ∀ n, ∀ r ≤ Ray.endTime U γ n, (γ (n + 1)).η r = (γ n).η r := by
  have hV : ∀ n, points (exhauster U n) ⊆ points (exhauster U (n + 1)) := fun n =>
    subset_closure.trans (hex.1 n).2.2
  exact ⟨monotone_nat_of_le_succ fun n => exitTime_mono_of_consistent hc hV n,
    fun n => (step_of_consistent hc n).2⟩

/-- `atPoint` reads the first stopped ray that is still alive. -/
theorem atPoint_eq_eta (U : Window) (z : ℂ) (γ : Ray) (t : ℝ) :
    Ray.atPoint U z γ t = (γ (sInf {n | t ≤ Ray.endTime (around U z) γ n})).η t + z := by
  show (γ (sInf {n | t ≤ Ray.endTime (around U z) γ n})).η (min t t) + z = _
  rw [min_self]

/-- One-step agreement along a monotone sequence of end times propagates. -/
theorem eta_agree_of_step {γ : Ray} {T : ℕ → ℝ} (hmono : Monotone T)
    (hstep : ∀ n, ∀ r ≤ T n, (γ (n + 1)).η r = (γ n).η r) {n i : ℕ} (hni : n ≤ i) {r : ℝ}
    (hr : r ≤ T n) : (γ i).η r = (γ n).η r := by
  induction i, hni using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => rw [hstep m r (hr.trans (hmono hnm)), ih]

/-- `hagree` of `geometry_finiteTrace`. -/
theorem atPoint_agree {U : Window} {z : ℂ} {γ : Ray}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r) {i : ℕ}
    {r : ℝ} (hr : r ≤ Ray.endTime (around U z) γ i) : Ray.atPoint U z γ r = (γ i).η r + z := by
  rw [atPoint_eq_eta]
  have hmem : i ∈ {n | r ≤ Ray.endTime (around U z) γ n} := hr
  have h1 := Nat.sInf_le hmem
  have h2 : r ≤ Ray.endTime (around U z) γ (sInf {n | r ≤ Ray.endTime (around U z) γ n}) :=
    Nat.sInf_mem (s := {n | r ≤ Ray.endTime (around U z) γ n}) ⟨i, hmem⟩
  rw [eta_agree_of_step hmono hstep h1 h2]

/-- `hagree` of `front_mem`. -/
theorem atPoint_agree_clock {U : Window} {z : ℂ} {γ : Ray}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r) {s : ℝ}
    (hs : Ray.live (around U z) γ s) {r : ℝ} (hr : r ≤ s) :
    Ray.atPoint U z γ r = (Ray.atClock (around U z) γ s).η r + z := by
  have h2 : s ≤ Ray.endTime (around U z) γ (sInf {n | s ≤ Ray.endTime (around U z) γ n}) :=
    Nat.sInf_mem (s := {n | s ≤ Ray.endTime (around U z) γ n}) hs
  rw [atPoint_agree hmono hstep (hr.trans h2)]
  show _ = (γ (sInf {n | s ≤ Ray.endTime (around U z) γ n})).η (min s r) + z
  rw [min_eq_right hr]

/-- `hgeo` of `lands_of_traces`: the `i`-th prefix trace is the start point together with the ray's
points up to `endTime i`, given continuity of the prefix parametrisation and agreement of
`atPoint` with the `i`-th stopped ray up to its exit. -/
theorem geometry_finiteTrace {U : Window} {z : ℂ} {γ : Ray} {i : ℕ}
    (hcont : ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else
      pt ((γ i).η (Ray.endTime (around U z) γ i + Real.log u))) unitInterval)
    (hagree : ∀ r ≤ Ray.endTime (around U z) γ i, Ray.atPoint U z γ r = (γ i).η r + z) :
    (Ray.geometry U z γ i).finiteTrace =
      insert z (Ray.atPoint U z γ '' Iic (Ray.endTime (around U z) γ i)) := by
  set T := Ray.endTime (around U z) γ i with hT
  have htr : (Ray.geometry U z γ i).trace = translate z ''
      ((fun u : ℝ => if u ≤ 0 then pt 0 else pt ((γ i).η (T + Real.log u))) '' unitInterval) := by
    show ((Ray.code (around U z) γ i).map (translate z)).trace = _
    rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate z)]
    congr 1
    exact N30_2Trace.trace_ofFun hcont
  ext q
  show pt q ∈ (Ray.geometry U z γ i).trace ↔ q ∈ insert z (Ray.atPoint U z γ '' Iic T)
  rw [htr, mem_insert_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hq⟩
    by_cases h0 : u ≤ 0
    · simp only [if_pos h0] at hq
      have h1 : pt (0 + z) = pt q := hq
      exact Or.inl ((OnePoint.coe_injective h1).symm.trans (zero_add z))
    · simp only [if_neg h0] at hq
      have hle : T + Real.log u ≤ T := by
        have := Real.log_nonpos hu.1 hu.2
        linarith
      have h1 : pt ((γ i).η (T + Real.log u) + z) = pt q := hq
      refine Or.inr ⟨T + Real.log u, hle, ?_⟩
      rw [hagree _ hle]
      exact OnePoint.coe_injective h1
  · rintro (hq | ⟨r, hr, rfl⟩)
    · rw [hq]
      refine ⟨pt 0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ?_⟩
      show pt (0 + z) = pt z
      rw [zero_add]
    · have hr' : r ≤ T := hr
      refine ⟨pt ((γ i).η r), ⟨Real.exp (r - T), ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩, ?_⟩
      · show (if Real.exp (r - T) ≤ 0 then pt 0 else pt ((γ i).η (T + Real.log (Real.exp (r - T))))) =
          pt ((γ i).η r)
        rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]
        congr 2
        ring
      · rw [hagree r hr']
        try rfl

/-- `hfront` of `lands_of_traces`, from continuity of the front parametrisation and agreement of
earlier `atPoint`s with the clock ray at `s`. -/
theorem front_mem {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hcont : ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else
      pt ((Ray.atClock (around U z) γ s).η (s + Real.log u))) unitInterval)
    (hagree : ∀ r ≤ s, Ray.live (around U z) γ r →
      Ray.atPoint U z γ r = (Ray.atClock (around U z) γ s).η r + z) :
    z ∈ (Ray.front U z γ s).finiteTrace ∧
      ∀ r ≤ s, Ray.live (around U z) γ r → Ray.atPoint U z γ r ∈ (Ray.front U z γ s).finiteTrace := by
  have htr : (Ray.front U z γ s).trace = translate z ''
      ((fun u : ℝ => if u ≤ 0 then pt 0 else
        pt ((Ray.atClock (around U z) γ s).η (s + Real.log u))) '' unitInterval) := by
    show (((Ray.atClock (around U z) γ s).prefixTo s).map (translate z)).trace = _
    rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate z)]
    congr 1
    exact N30_2Trace.trace_ofFun hcont
  refine ⟨?_, fun r hr hlive => ?_⟩
  · show pt z ∈ (Ray.front U z γ s).trace
    rw [htr]
    refine ⟨pt 0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ?_⟩
    show pt (0 + z) = pt z
    rw [zero_add]
  · show pt (Ray.atPoint U z γ r) ∈ (Ray.front U z γ s).trace
    rw [htr, hagree r hr hlive]
    refine ⟨pt ((Ray.atClock (around U z) γ s).η r), ⟨Real.exp (r - s), ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩, rfl⟩
    show (if Real.exp (r - s) ≤ 0 then pt 0 else
        pt ((Ray.atClock (around U z) γ s).η (s + Real.log (Real.exp (r - s))))) =
      pt ((Ray.atClock (around U z) γ s).η r)
    rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]
    congr 2
    ring

/-- (e3) from traces. -/
theorem lands_of_traces {U : Window} {z : ℂ} {γ : Ray} {w : Sph} {s : ℝ}
    (hfresh : Ray.fresh U z γ s)
    (hfront : z ∈ (Ray.front U z γ s).finiteTrace ∧
      ∀ r ≤ s, Ray.live (around U z) γ r → Ray.atPoint U z γ r ∈ (Ray.front U z γ s).finiteTrace)
    (hgeo : ∀ i, (Ray.geometry U z γ i).finiteTrace =
      insert z (Ray.atPoint U z γ '' Iic (Ray.endTime (around U z) γ i)))
    (htr : ∀ ε > 0, ∃ i, s < Ray.endTime (around U z) γ i ∧ ∀ j,
      (Ray.geometry U z γ j).finiteTrace \ (Ray.geometry U z γ i).finiteTrace ⊆
        {q | sdist (pt q) w < ε}) :
    Ray.lands U z γ w := by
  intro ε hε
  obtain ⟨i, hsi, hi⟩ := htr ε hε
  refine ⟨i, fun t ht hit => ?_⟩
  have hst : s < t := hsi.trans hit
  have hE : t ∈ {t | s ≤ t ∧ Ray.live (around U z) γ t} := ⟨hst.le, ht⟩
  have hnf : Ray.atPoint U z γ t ∉ (Ray.front U z γ s).finiteTrace := hfresh.2.2 t hE hst
  obtain ⟨j, hj⟩ := ht
  have hmem : Ray.atPoint U z γ t ∈ (Ray.geometry U z γ j).finiteTrace := by
    rw [hgeo j]
    exact mem_insert_of_mem _ ⟨t, hj, rfl⟩
  have hnot : Ray.atPoint U z γ t ∉ (Ray.geometry U z γ i).finiteTrace := by
    rw [hgeo i]
    rintro (h | ⟨r, hr, hrt⟩)
    · exact hnf (by rw [h]; exact hfront.1)
    · by_cases hrs : s ≤ r
      · have hrE : r ∈ {t | s ≤ t ∧ Ray.live (around U z) γ t} := ⟨hrs, i, hr⟩
        have hrt' : r = t := hfresh.2.1 hrE hE hrt
        have hr' : r ≤ Ray.endTime (around U z) γ i := hr
        linarith
      · exact hnf (by rw [← hrt]; exact hfront.2 r (not_le.1 hrs).le ⟨i, hr⟩)
  exact hi j ⟨hmem, hnot⟩

/-- **(e3), decoded form.** For a consistent ray along the exhauster, with continuous prefix and
front parametrisations, freshness at `s` and shrinking trace differences give landing. -/
theorem lands_of_decoded {U : Window} {z : ℂ} {γ : Ray} {w : Sph} {s : ℝ}
    (hex : Exhausts (around U z) (exhauster (around U z)))
    (hc : Ray.consistent (exhauster (around U z)) γ)
    (hcont : ∀ i, ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else
      pt ((γ i).η (Ray.endTime (around U z) γ i + Real.log u))) unitInterval)
    (hcontF : ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else
      pt ((Ray.atClock (around U z) γ s).η (s + Real.log u))) unitInterval)
    (hfresh : Ray.fresh U z γ s)
    (htr : ∀ ε > 0, ∃ i, s < Ray.endTime (around U z) γ i ∧ ∀ j,
      (Ray.geometry U z γ j).finiteTrace \ (Ray.geometry U z γ i).finiteTrace ⊆
        {q | sdist (pt q) w < ε}) :
    Ray.lands U z γ w := by
  obtain ⟨hmono, hstep⟩ := mono_step_of_consistent hex hc
  exact lands_of_traces hfresh
    (front_mem hcontF fun r hr _ => atPoint_agree_clock hmono hstep hfresh.1 hr)
    (fun i => geometry_finiteTrace (hcont i) fun r hr => atPoint_agree hmono hstep hr) htr

/-- A stopped admissible ray is prefix regular (continuous, tending to the centre at `−∞`). -/
theorem prefixRegular_of_stopped {e : PlaneRay} {V : Window} (he : e.stoppedAt V)
    (ha : e.admissibleTo (e.exitTime V)) : e ∈ N22_1.PrefixRegular :=
  N22_1.prefixRegular_of_cont (N22_1.continuous_stopped_plane he ha) ha.1.1

/-- Freezing at a time keeps prefix regularity. -/
theorem absolute_mem_prefixRegular {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) :
    e.absolute s ∈ N22_1.PrefixRegular := by
  have hmin : Continuous fun r : ℝ => min s r := continuous_const.min continuous_id
  refine N22_1.prefixRegular_of_cont ?_ ?_
  · obtain ⟨⟨hU, hη⟩, hX⟩ := he.1
    exact ⟨⟨hU.comp hmin, hη.comp hmin⟩, hX.comp hmin⟩
  · refine (N22_1.prefixRegular_tendsto he).congr' ?_
    filter_upwards [eventually_le_atBot s] with u hu
    show e.η u = e.η (min s u)
    rw [min_eq_right hu]

/-- Almost surely every stopped coordinate of a law with exit marginals is prefix regular. -/
theorem ae_prefixRegular_of_exitLaws {U : Window} {J : Measure (MaxPair U)} {p : Seed}
    {m : ℂ → ℝ} {V : ℕ → Window}
    (hlaw : ∀ i, HasLawOn J (fun x => (x.1 i, x.2)) (exitJoint p m (V i) U))
    (hspec : ∀ i, ExitPrescription p m (V i) (exitJoint p m (V i) U)) :
    ∀ᵐ x ∂J, ∀ i, x.1 i ∈ N22_1.PrefixRegular := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ z ∂exitJoint p m (V i) U, z.1 ∈ N22_1.PrefixRegular := by
    filter_upwards [(hspec i).2.1] with z hz
    exact prefixRegular_of_stopped hz.1 hz.2.1
  rw [← (hlaw i).2] at h
  exact ae_of_ae_map (hlaw i).1 (p := fun z : ExitPair U => z.1 ∈ N22_1.PrefixRegular) h

/-- **(e3), regular form.** `lands_of_decoded` with the continuity inputs supplied by prefix
regularity of every stopped coordinate (almost sure, `ae_prefixRegular_of_exitLaws`). -/
theorem lands_of_regular {U : Window} {z : ℂ} {γ : Ray} {w : Sph} {s : ℝ}
    (hex : Exhausts (around U z) (exhauster (around U z)))
    (hc : Ray.consistent (exhauster (around U z)) γ) (hreg : ∀ i, γ i ∈ N22_1.PrefixRegular)
    (hfresh : Ray.fresh U z γ s)
    (htr : ∀ ε > 0, ∃ i, s < Ray.endTime (around U z) γ i ∧ ∀ j,
      (Ray.geometry U z γ j).finiteTrace \ (Ray.geometry U z γ i).finiteTrace ⊆
        {q | sdist (pt q) w < ε}) :
    Ray.lands U z γ w :=
  lands_of_decoded hex hc
    (fun i => (N22_1.continuous_prefixFun (hreg i) _).continuousOn)
    (N22_1.continuous_prefixFun (absolute_mem_prefixRegular
      (hreg (sInf {n | s ≤ Ray.endTime (around U z) γ n})) s) s).continuousOn
    hfresh htr

end IGBlueprint.Lib.N27_1
