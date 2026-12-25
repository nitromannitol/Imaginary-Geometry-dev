import MoT.S06O3A
import MoT.Sk06Def

/-!
# P2, part A: one good path of an exploration; its gaps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

variable {γ w : ℝ} {Ω : Type} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} {ω : Ω}

variable (γ D S H pos ω) in
/-- The almost sure properties of an exploration, for one path. -/
structure Path : Prop where
  cont : Continuous fun t => D t ω
  nonneg : ∀ t, 0 ≤ D t ω
  mono : Monotone fun j => S j ω
  zero : ∀ j, D (S j ω) ω = 0
  exhaust : ∀ t, ∃ j, t ≤ S j ω
  chart : ∀ s t, Together D S ω s t → H t ω = slide (pos t ω - pos s ω) (H s ω)
  cut : ∀ g : Gap D S ω, ContinuousOn (fun t => pos t ω) (Ioo g.1.1 g.1.2) ∧
    StrictMonoOn (fun t => pos t ω) (Ioo g.1.1 g.1.2) ∧ (fun t => pos t ω) '' Ioo g.1.1 g.1.2 = univ
  modes : ∀ t, S 0 ω ≤ t → 0 < D t ω → GoodModes (H t ω)
  area : ∀ t, S 0 ω ≤ t → 0 < D t ω →
    QuantumZipper.IsVagueLimitOn (points quantumStrip) (areaSeq γ (H t ω)) (qArea γ (H t ω)) ∧
    diffuseSupport (points quantumStrip) (qArea γ (H t ω)) ∧ ∀ x : ℝ, qArea γ (H t ω) {z | z.re = x} = 0
  finite : ∀ j, (∑' g : Gap D S ω, if g.1.2 ≤ S j ω then g.area γ H else 0) < ⊤

theorem ae_path [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : Filtration ℝ≥0 mΩ} (E : Exploration γ w P 𝒢 D S H pos) :
    ∀ᵐ ω ∂P, Path γ D S H pos ω := by
  filter_upwards [E.cont, E.nonneg, E.mono, E.zero, E.exhaust, E.chart, E.cut, E.modes, E.area, E.finite]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- A dense sequence of times (the "rational times" of the text). -/
def rt (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

theorem exists_rt {s t : ℝ≥0} (h : s < t) : ∃ n, s < rt n ∧ rt n < t := by
  obtain ⟨_, ⟨n, rfl⟩, h1⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between h
  exact ⟨n, h1⟩

/-! ## Gaps -/

theorem tg_symm {s t : ℝ≥0} (h : Together D S ω s t) : Together D S ω t s := by
  unfold Together at h ⊢; rwa [min_comm, uIcc_comm]

theorem tg_left {s t : ℝ≥0} (h : Together D S ω s t) : S 0 ω ≤ s ∧ 0 < D s ω :=
  ⟨h.1.trans (min_le_left _ _), h.2 _ left_mem_uIcc⟩

theorem tg_right {s t : ℝ≥0} (h : Together D S ω s t) : S 0 ω ≤ t ∧ 0 < D t ω := tg_left (tg_symm h)

theorem mid_mem (g : Gap D S ω) : g.mid ∈ Ioo g.1.1 g.1.2 := by
  have h : (g.1.1 : ℝ) < g.1.2 := g.2.1.lt
  constructor <;> rw [← NNReal.coe_lt_coe] <;> unfold Gap.mid <;> push_cast <;> linarith

namespace Path

variable (p : Path γ D S H pos ω)
include p

theorem gap_pos (g : Gap D S ω) {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) : S 0 ω ≤ t ∧ 0 < D t ω :=
  ⟨g.2.2.trans ht.1.le, lt_of_le_of_ne (p.nonneg t) fun h => g.2.1.empty t ht h.symm⟩

theorem exists_gap {t : ℝ≥0} (h0 : S 0 ω ≤ t) (ht : 0 < D t ω) : ∃ g : Gap D S ω, t ∈ Ioo g.1.1 g.1.2 := by
  have hZ : IsClosed {u : ℝ≥0 | D u ω = 0} := isClosed_eq p.cont continuous_const
  obtain ⟨j, hj⟩ := p.exhaust t
  have hA := (hZ.inter isClosed_Iic).csSup_mem (s := {u : ℝ≥0 | D u ω = 0} ∩ Iic t) ⟨S 0 ω, p.zero 0, h0⟩ ⟨t, fun u hu => hu.2⟩
  have hB := (hZ.inter isClosed_Ici).csInf_mem (s := {u : ℝ≥0 | D u ω = 0} ∩ Ici t) ⟨S j ω, p.zero j, hj⟩ ⟨t, fun u hu => hu.2⟩
  set a := sSup ({u : ℝ≥0 | D u ω = 0} ∩ Iic t)
  set b := sInf ({u : ℝ≥0 | D u ω = 0} ∩ Ici t)
  have ha : a < t := lt_of_le_of_ne hA.2 fun h => ht.ne' (h ▸ hA.1)
  have hb : t < b := lt_of_le_of_ne hB.2 fun h => ht.ne' (h ▸ hB.1)
  refine ⟨⟨(a, b), ⟨ha.trans hb, hA.1, hB.1, fun u hu h => ?_⟩, le_csSup ⟨t, fun u hu => hu.2⟩ ⟨p.zero 0, h0⟩⟩, ha, hb⟩
  rcases le_total u t with h1 | h1
  · exact (le_csSup (⟨t, fun u hu => hu.2⟩ : BddAbove ({u : ℝ≥0 | D u ω = 0} ∩ Iic t)) ⟨h, h1⟩).not_gt hu.1
  · exact (csInf_le (⟨t, fun u hu => hu.2⟩ : BddBelow ({u : ℝ≥0 | D u ω = 0} ∩ Ici t)) ⟨h, h1⟩).not_gt hu.2

theorem together (g : Gap D S ω) {s t : ℝ≥0} (hs : s ∈ Ioo g.1.1 g.1.2) (ht : t ∈ Ioo g.1.1 g.1.2) : Together D S ω s t :=
  ⟨le_min (p.gap_pos g hs).1 (p.gap_pos g ht).1, fun _ hr => (p.gap_pos g (ordConnected_Ioo.uIcc_subset hs ht hr)).2⟩

omit p in
theorem _root_.MoT.S06P2.mem_gap (g : Gap D S ω) {s t : ℝ≥0} (hs : s ∈ Ioo g.1.1 g.1.2) (h : Together D S ω s t) : t ∈ Ioo g.1.1 g.1.2 := by
  have h1 : 0 < D t ω := (tg_right h).2
  constructor <;> by_contra hn <;> rw [not_lt] at hn
  · exact (h.2 _ (mem_uIcc.2 (Or.inr ⟨hn, hs.1.le⟩))).ne' g.2.1.left
  · exact (h.2 _ (mem_uIcc.2 (Or.inl ⟨hs.2.le, hn⟩))).ne' g.2.1.right

omit p in
theorem _root_.MoT.S06P2.gap_eq {g g' : Gap D S ω} {t : ℝ≥0} (h : t ∈ Ioo g.1.1 g.1.2) (h' : t ∈ Ioo g'.1.1 g'.1.2) : g = g' := by
  have key : ∀ {g g' : Gap D S ω}, t ∈ Ioo g.1.1 g.1.2 → t ∈ Ioo g'.1.1 g'.1.2 → g'.1.1 ≤ g.1.1 ∧ g.1.2 ≤ g'.1.2 := fun {g g'} h h' => by
    constructor <;> by_contra hn <;> rw [not_le] at hn
    · exact g.2.1.empty _ ⟨hn, h'.1.trans h.2⟩ g'.2.1.left
    · exact g.2.1.empty _ ⟨h.1.trans h'.2, hn⟩ g'.2.1.right
  have h1 := key h h'
  have h2 := key h' h
  exact Subtype.ext (Prod.ext (h2.1.antisymm h1.1) (h1.2.antisymm h2.2))

/-- Times of one gap between two times of it are in it; so a later time is either together with an earlier one or after a zero. -/
theorem le_left (g : Gap D S ω) {s t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) (hst : s ≤ t) (h : ¬ Together D S ω s t) : s ≤ g.1.1 := by
  by_contra hn
  exact h (p.together g ⟨not_le.1 hn, hst.trans_lt ht.2⟩ ht)

theorem gap_end (g : Gap D S ω) {t : ℝ≥0} {j : ℕ} (ht : t ∈ Ioo g.1.1 g.1.2) (h : t < S j ω) : g.1.2 ≤ S j ω := by
  by_contra hn
  exact g.2.1.empty _ ⟨ht.1.trans h, not_le.1 hn⟩ (p.zero j)

/-! ## The radial coordinate and the position in a gap -/

theorem a0_eq {s t : ℝ≥0} (h : Together D S ω s t) : a0 H t ω = mode 0 (H s ω) (pos t ω - pos s ω) := by
  unfold a0; rw [p.chart s t h, S06O3.mode_slide', zero_add]

theorem continuousOn_a0 (g : Gap D S ω) : ContinuousOn (fun t => a0 H t ω) (Ioo g.1.1 g.1.2) := by
  have hm := mid_mem g
  have h1 := ((p.modes _ (p.gap_pos g hm).1 (p.gap_pos g hm).2).exist 0).1
  exact (h1.comp_continuousOn ((p.cut g).1.sub continuousOn_const)).congr fun t ht => p.a0_eq (p.together g hm ht)

end Path

end MoT.S06P2
