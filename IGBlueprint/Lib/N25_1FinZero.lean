import IGBlueprint.Lib.N25_1FinDisc
import IGBlueprint.Lib.N25_1FinSrv
import IGBlueprint.Lib.N25_1FinSeedP

/-!
# Node 25.1: schedules of seeds

`seeds_or_positive`: an adapted schedule either is almost surely one fixed schedule of seeds, or
almost surely contains a positive request. `trivial_seeds`: in the first case the germ is trivial.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N25_1Fin

open N22_1Fin N30_2Rec N30_2Meas

variable {n l : ℕ} {U : Window} {z : Fin n → ℂ}

/-- The report of seeds. -/
def seedRep (d : Disclosure) (L : RequestList n) : Reports n :=
  L.map fun r => (r.label, r.atCut, r.shows d, default)

theorem report_seeds (γ : Fin n → Ray) (d : Disclosure) {L : RequestList n}
    (hL : ∀ r ∈ L, r.atCut = .seed) : Request.report U z γ L d = seedRep d L := by
  unfold Request.report seedRep
  refine List.map_congr_left fun r hr => ?_
  simp only [hL r hr, ite_true]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {γ : Ω → Fin n → Ray} {s : Ω → Schedule n l}

omit [IsProbabilityMeasure P] in
theorem adapted_at (ha : Schedule.adapted U z P γ s .all) (j : Fin l) :
    (∃ f : Reports n → Fin n × Bool, ∀ᵐ x ∂P,
      f (Request.report U z (γ x) ((List.ofFn (s x)).take j) .all) =
        ((s x j).label, decide ((s x j).atCut = .seed))) ∧
    ∃ g : Reports n → Bool, ∀ᵐ x ∂P, g (Request.report U z (γ x) ((List.ofFn (s x)).take j ++
      [⟨(s x j).label, (s x j).atCut, true⟩]) .all) = (s x j).showMark := by
  obtain ⟨-, h1, h2, -⟩ := ha.2 j
  obtain ⟨-, f, -, hf⟩ := h1
  obtain ⟨-, g, -, hg⟩ := h2
  exact ⟨⟨f, hf⟩, ⟨g, hg⟩⟩

theorem seeds_append {L : RequestList n} (hL : ∀ r ∈ L, r.atCut = .seed) (i₀ : Fin n) (m : Bool) :
    ∀ r ∈ L ++ [(⟨i₀, .seed, m⟩ : Request n)], r.atCut = .seed := fun r hr => by
  rcases List.mem_append.1 hr with h | h
  · exact hL r h
  · rw [List.mem_singleton.1 h]

theorem request_eq {r : Request n} {i₀ : Fin n} {m₀ : Bool} (h1 : r.label = i₀)
    (h2 : r.atCut = .seed) (h3 : r.showMark = m₀) : r = ⟨i₀, .seed, m₀⟩ := by
  obtain ⟨a, c, m⟩ := r
  have h1' : a = i₀ := h1
  have h2' : c = .seed := h2
  have h3' : m = m₀ := h3
  rw [h1', h2', h3']

theorem seeds_take (ha : Schedule.adapted U z P γ s .all) (k : ℕ) (hk : k ≤ l) :
    (∃ L : RequestList n, (∀ r ∈ L, r.atCut = .seed) ∧ ∀ᵐ x ∂P, (List.ofFn (s x)).take k = L) ∨
      ∀ᵐ x ∂P, Schedule.positive (s x) := by
  induction k with
  | zero => exact Or.inl ⟨[], fun _ h => absurd h List.not_mem_nil, ae_of_all _ fun x => rfl⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨L, hL, hx⟩ | h
    · obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := adapted_at ha ⟨k, hk⟩
      -- label and flag
      have h3 : ∀ᵐ x ∂P, ((s x ⟨k, hk⟩).label, decide ((s x ⟨k, hk⟩).atCut = .seed)) =
          f (seedRep .all L) := by
        filter_upwards [hx, hf] with x h4 h5
        rw [← h5, h4, report_seeds _ _ hL]
      generalize hv : f (seedRep .all L) = v at h3
      obtain ⟨i₀, b₀⟩ := v
      cases b₀ with
      | true =>
        left
        have h4 : ∀ᵐ x ∂P, (s x ⟨k, hk⟩).atCut = .seed := h3.mono fun x h5 =>
          of_decide_eq_true (congrArg Prod.snd h5)
        refine ⟨L ++ [⟨i₀, .seed, g (seedRep .all (L ++ [⟨i₀, .seed, true⟩]))⟩],
          seeds_append hL _ _, ?_⟩
        filter_upwards [hx, h3, h4, hg] with x h5 h6 h7 h8
        have h9 : (s x ⟨k, hk⟩).label = i₀ := congrArg Prod.fst h6
        rw [h5, h9, h7, report_seeds _ _ (seeds_append hL _ _)] at h8
        rw [take_succ_ofFn (s x) ⟨k, hk⟩, h5, request_eq h9 h7 h8.symm]
      | false =>
        right
        filter_upwards [h3] with x h5
        exact ⟨⟨k, hk⟩, of_decide_eq_false (congrArg Prod.snd h5)⟩
    · exact Or.inr h

/-- **Zero-one law for positive requests.** -/
theorem seeds_or_positive (ha : Schedule.adapted U z P γ s .all) :
    (∃ s₀ : Schedule n l, (∀ i, (s₀ i).atCut = .seed) ∧ ∀ᵐ x ∂P, s x = s₀) ∨
      ∀ᵐ x ∂P, Schedule.positive (s x) := by
  rcases seeds_take ha l le_rfl with ⟨L, hL, hx⟩ | h
  · left
    have hx' : ∀ᵐ x ∂P, List.ofFn (s x) = L := hx.mono fun x h => by
      rwa [List.take_of_length_le (by simp)] at h
    obtain ⟨x₀, h0⟩ := hx'.exists
    refine ⟨s x₀, fun i => hL _ ?_, hx'.mono fun x h => List.ofFn_injective (h.trans h0.symm)⟩
    rw [← h0]; exact List.mem_ofFn.2 ⟨i, rfl⟩
  · exact Or.inr h

omit [MeasurableSpace Ω] in
theorem record_seeds {s₀ : Schedule n l} (hs : ∀ i, (s₀ i).atCut = .seed) (γ : Fin n → Ray)
    (d : Disclosure) : Schedule.record U z γ s₀ d = seedRep d (List.ofFn s₀) :=
  report_seeds _ _ fun r hr => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
    exact hs i

/-- The seeds of a schedule. -/
def seedSet (z : Fin n → ℂ) (s₀ : Schedule n l) : Set ℂ := range fun i => z (s₀ i).label

theorem seedSet_finite (s₀ : Schedule n l) : (seedSet z s₀).Finite := finite_range _

theorem wall_seeds (hz : ∀ i, z i ∈ points U) {s₀ : Schedule n l}
    (hs : ∀ i, (s₀ i).atCut = .seed) (γ : Fin n → Ray) :
    points U \ points (Schedule.outside U z γ s₀) = seedSet z s₀ := by
  have e : (⋃ i, (s₀ i).seen U z γ) = seedSet z s₀ := by
    unfold Request.seen
    simp only [hs]
    ext w
    rw [mem_iUnion]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  rw [points_outside, e, (seedSet_finite s₀).isClosed.closure_eq]
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨h1, h3⟩
  · intro h
    refine ⟨?_, fun h2 => h2.2 h⟩
    obtain ⟨i, rfl⟩ := h
    exact hz _

variable {b : Background} {h : Ω → Fld b.U}

omit [IsProbabilityMeasure P] in
/-- Events of the germ are seen near the seeds. -/
theorem known_of_germ (hz : ∀ i, z i ∈ points b.U) {s₀ : Schedule n l}
    (hs : ∀ i, (s₀ i).atCut = .seed) (hx : ∀ᵐ x ∂P, s x = s₀) (d : Disclosure) {S : Set Ω}
    (hS : Known P (germ b P h (fun x => Schedule.record b.U z (γ x) (s x) d)
      fun x => Schedule.outside b.U z (γ x) (s x)) S) (m : ℕ) :
    Known P (sees b h (seedWin b.U (seedSet z s₀) m)) S := by
  obtain ⟨S₁, hS₁, hSS⟩ := hS
  have h1 := (iInf_le (fun m => readSigma P fun x => (Schedule.record b.U z (γ x) (s x) d,
    germPatch b (h x) (Schedule.outside b.U z (γ x) (s x)) m)) m) _ hS₁
  have h2 : MeasurableSet[readSigma P fun x => (Schedule.record b.U z (γ x) (s x) d,
    germPatch b (h x) (Schedule.outside b.U z (γ x) (s x)) m)] S₁ := h1
  rw [readSigma_eq] at h2
  obtain ⟨-, _, ⟨B, hB, rfl⟩, hSB⟩ := h2
  let O := seedWin b.U (seedSet z s₀) m
  let c : Fld O → Reports n × Patch := fun g => (seedRep d (List.ofFn s₀), ⟨O, g⟩)
  have hc : Measurable c := measurable_const.prodMk (N30_2PatchReplay.measurable_patch_mk O)
  refine ⟨(fun x => b.gauge.localize O (h x)) ⁻¹' (c ⁻¹' B), ⟨c ⁻¹' B, hc hB, rfl⟩, ?_⟩
  filter_upwards [hSS, hSB, hx] with x h3 h4 h5
  refine (h3.trans h4).trans ?_
  show (_, germPatch b (h x) _ m) ∈ B ↔ c (b.gauge.localize O (h x)) ∈ B
  have e : grid b.U (b.wall (Schedule.outside b.U z (γ x) s₀)) m = O := by
    show grid b.U (points b.U \ points (Schedule.outside b.U z (γ x) s₀)) m = O
    rw [wall_seeds hz hs, grid_eq]; rfl
  rw [h5, record_seeds hs]
  have key : ∀ O' : Window, O' = O → ((seedRep d (List.ofFn s₀),
      (⟨O', b.gauge.localize O' (h x)⟩ : Patch)) ∈ B ↔ c (b.gauge.localize O (h x)) ∈ B) := by
    rintro _ rfl; exact Iff.rfl
  exact key _ e

omit [IsProbabilityMeasure P] in
/-- **The germ at seeds is trivial.** -/
theorem trivial_seeds (hz : ∀ i, z i ∈ points b.U) {s₀ : Schedule n l}
    (hs : ∀ i, (s₀ i).atCut = .seed) (hx : ∀ᵐ x ∂P, s x = s₀) (d : Disclosure)
    (h01 : ∀ {K : Set ℂ}, K.Finite → ∀ {S : Set Ω},
      (∀ m, Known P (sees b h (seedWin b.U K m)) S) → P S = 0 ∨ P Sᶜ = 0) :
    TrivialAt P (germ b P h (fun x => Schedule.record b.U z (γ x) (s x) d)
      fun x => Schedule.outside b.U z (γ x) (s x)) := fun _ hS =>
  h01 (seedSet_finite s₀) fun m => known_of_germ hz hs hx d hS m

end IGBlueprint.Lib.N25_1Fin
