import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_4FinChn
import MoT.S12G
import MoT.S05M2A

/-!
# 13.S2, part C: a Borel list of the components on one side of a chord

`slot s q k` is the set of chords for which the pocket `q k` counts: it lies on the side `s`, contains the point `k` of a dense sequence, and no earlier one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13S2

/-- A dense sequence. -/
def spot (k : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ k

/-- The chords for which the entry `k` of the list `q` counts. -/
def slot (s : Side) (q : ℕ → Curve → Pocket) (k : ℕ) : Set Curve :=
  {c | (q k c).ofChord c ∧ (q k c).side = s ∧ spot k ∈ points (q k c).dom ∧ ∀ i < k, spot i ∉ points (q k c).dom}

theorem measurable_parts : Measurable fun p : Pocket => (p.side, p.first, p.last, p.dom, p.chart, p.arg,
    decide (ContinuousOn p.chart (closure half) ∧ ContinuousOn p.arg H)) := comap_measurable _

theorem measurable_first : Measurable fun p : Pocket => p.first := measurable_parts.snd.fst
theorem measurable_dom : Measurable fun p : Pocket => p.dom := measurable_parts.snd.snd.snd.fst
theorem measurable_chart (z : Sph) : Measurable fun p : Pocket => p.chart z :=
  (measurable_pi_apply z).comp measurable_parts.snd.snd.snd.snd.fst

theorem measurableSet_slot {s : Side} {q : ℕ → Curve → Pocket} (hq : ∀ k, Measurable (q k)) (k : ℕ) : MeasurableSet (slot s q k) := by
  have h1 : ∀ i, MeasurableSet {c | spot i ∈ points (q k c).dom} := fun i =>
    ((measurable_dom.comp (hq k)).prodMk measurable_const) S05M2.meas_mem
  have h2 : MeasurableSet {c | (q k c).side = s} :=
    (measurable_parts.fst.comp (hq k)) (MeasurableSet.of_discrete (s := ({s} : Set Side)))
  refine (N34_4.OfChordMeas.measurableSet_ofChord (hq k) measurable_id).inter (h2.inter ((h1 k).inter ?_))
  have h3 : {c | ∀ i < k, spot i ∉ points (q k c).dom} = ⋂ i, ⋂ _ : i < k, {c | spot i ∈ points (q k c).dom}ᶜ := by ext; simp
  have h4 : MeasurableSet {c | ∀ i < k, spot i ∉ points (q k c).dom} := by
    rw [h3]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (h1 i).compl
  exact h4

/-- Two components with a common point are the same. -/
theorem dom_eq_of_mem {c : Curve} {p q : Pocket} (hp : p.ofChord c) (hq : q.ofChord c) {z : ℂ} (h1 : z ∈ points p.dom) (h2 : z ∈ points q.dom) :
    p.dom = q.dom := by
  obtain ⟨a, -, ha⟩ := hp.2.2.2.1
  obtain ⟨b, -, hb⟩ := hq.2.2.2.1
  have e : points p.dom = points q.dom := by
    rw [ha] at h1; rw [hb] at h2
    rw [ha, hb, connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  exact SetLike.coe_injective e

/-- Different entries which count are different components. -/
theorem slot_inj {s : Side} {q : ℕ → Curve → Pocket} {c : Curve} {i k : ℕ} (hi : c ∈ slot s q i) (hk : c ∈ slot s q k)
    (h : (q i c).dom = (q k c).dom) : i = k := by
  rcases lt_trichotomy i k with h1 | h1 | h1
  · exact absurd (h ▸ hi.2.2.1) (hk.2.2.2 i h1)
  · exact h1
  · exact absurd (h.symm ▸ hk.2.2.1) (hi.2.2.2 k h1)

/-- **The list**: Borel, and for almost every chord every component on the side `s` is listed. -/
theorem exists_list (s : Side) {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) [IsProbabilityMeasure (adjLaw k l r)] :
    ∃ q : ℕ → Curve → Pocket, (∀ i, Measurable (q i)) ∧
      ∀ᵐ c ∂adjLaw k l r, ∀ p : Pocket, p.ofChord c → p.side = s → ∃ i, c ∈ slot s q i ∧ (q i c).dom = p.dom := by
  have hg := (S12G.chord_geometry hk hl hr).1
  have hm : ∀ i : ℕ, Measurable fun c : Curve => ((fun _ : ℕ => spot i), c) := fun i => measurable_const.prodMk measurable_id
  have hsel : ∀ i : ℕ, ∃ q : (ℕ → ℂ) × Curve → Pocket, Measurable q ∧
      ∀ᵐ y ∂(adjLaw k l r).map (fun c => ((fun _ : ℕ => spot i), c)), N34_4.PocketAt s (q y) y.1 y.2 := fun i => by
    refine N34_4.pocket_choice s _ ?_
    have hinj : MeasurableEmbedding fun c : Curve => ((fun _ : ℕ => spot i), c) := measurableEmbedding_prodMk_left _
    refine hinj.ae_map_iff.2 ?_
    filter_upwards [hg] with c hc
    refine ⟨hc.simple, hc.chord, ?_⟩
    by_cases h : avoid k ≤ s.select l r
    · obtain ⟨A, ⟨p, hp, hs, -⟩, -⟩ := (hc.one s h).2.1
      exact ⟨p, hp, hs⟩
    · obtain ⟨A, p, hp, hs, -⟩ := (hc.many s (not_le.1 h)).1.nonempty
      exact ⟨p, hp, hs⟩
  choose Q hQ hQ' using hsel
  refine ⟨fun i c => Q i ((fun _ => spot i), c), fun i => (hQ i).comp (hm i), ?_⟩
  have h1 : ∀ᵐ c ∂adjLaw k l r, ∀ i, N34_4.PocketAt s (Q i ((fun _ => spot i), c)) (fun _ => spot i) c :=
    ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable (hQ' i)
  filter_upwards [h1] with c hc p hp hs
  have hne : ∃ i, spot i ∈ points p.dom := by
    have h2 : (points p.dom).Nonempty := by
      obtain ⟨z, hz, e⟩ := hp.2.2.2.1
      exact ⟨z, e ▸ mem_connectedComponentIn hz⟩
    exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open p.dom.isOpen h2
  set i := Nat.find hne with hi
  have h2 : spot i ∈ points p.dom := Nat.find_spec hne
  have h3 := hc i
  have h4 := h3.2.2.1 ⟨p, hp, hs, h2⟩
  have h5 := dom_eq_of_mem h3.1 hp h4 h2
  exact ⟨i, ⟨h3.1, h3.2.1, h4, fun j hj => by rw [h5]; exact Nat.find_min hne hj⟩, h5⟩

end MoT.S13S2
