import IGBlueprint.Lib.N79_1DltEvt
import IGBlueprint.Lib.N79_1DltRdr
import IGBlueprint.Lib.N79_1SndJExtends
import IGBlueprint.Lib.N47_3FinEar
import IGBlueprint.Lib.N63_1FinCvd

/-!
# `StepMeas` of 79.1: the conditions at one level

For the grown cut `J` of one level the conditions of the event `StepGood` are those of the Borel relation: the reading map (`cut_iff`), the
stopped tail (`tail_iff`), the start along an edge line (`start_iff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlt

open IGBlueprint IGBlueprint.Lib AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail

theorem tail_iff {I J : AnnularCut} {x : ℝ} (hx : 0 < x) (hJ : J.modulus = x) {f : Rd} {Φ : ℂ → ℂ} (h : EqOn f Φ (cs x)) {B C : Curve} :
    IsStoppedTail I J Φ B C ↔ ∃ T, TailE x J.force f B C T := by
  subst hJ
  have e1 : J.strip ∪ J.base = pt '' {z : ℂ | z.re ∈ Ico 0 J.modulus} := by
    unfold AnnularCut.strip AnnularCut.base
    rw [← image_union]
    congr 1
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1.le, hz.2⟩
      · exact ⟨(show z.re = 0 from hz).ge, by rw [show z.re = 0 from hz]; exact hx⟩
    · rintro ⟨h1, h2⟩
      rcases h1.eq_or_lt with h3 | h3
      · exact Or.inr h3.symm
      · exact Or.inl ⟨h3, h2⟩
  have e2 : ∀ C : Curve, C.trace ⊆ pt '' {z : ℂ | z.re ∈ Ico 0 J.modulus} →
      C.map (fun q => pt (f (value q))) = C.map fun q => pt (Φ (value q)) := fun C hC => map_congr' fun q hq => by
    obtain ⟨z, hz, rfl⟩ := hC hq
    exact congrArg pt (h ⟨hz.1, hz.2.le⟩)
  constructor
  · rintro ⟨⟨T, hT, hm⟩, hs, hst, hf, ht⟩
    rw [e1] at ht
    exact ⟨T, hT, ⟨ofFinite ht, hm.trans (e2 C ht).symm⟩, hs, hst, hf, ht⟩
  · rintro ⟨T, hT, ⟨-, hm⟩, hs, hst, hf, ht⟩
    exact ⟨⟨T, hT, hm.trans (e2 C ht)⟩, hs, hst, hf, e1 ▸ ht⟩

/-- **The reading maps of a grown cut.** -/
theorem cut_iff {p : PairParameters} {I J : AnnularCut} {h : Fld I.window} {x : ℝ} (hI : I.marked) (sI : I.separated) (sJ : J.separated)
    (hg : I.grownIn p h x J) {f : ℂ → ℂ} :
    (∃ A T Φ, I.lineBefore p h false A ∧ GrownAt I A T J ∧ Reads I (A.part 0 T) J Φ ∧ Closes I J Φ f) ↔ IsRd I J f := by
  obtain ⟨A, hA, ho, hJ, -, -, -, T, hT, hst, Φ, hΦ⟩ := hg
  constructor
  · rintro ⟨A', T', Φ', hA', hG', hR', hC'⟩
    exact isRd_of_closes hJ.2.2.2.1 hR' hC'
  · intro hf
    have g : Grown I J A T Φ := ⟨hI, sI, hJ, sJ, ho, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩, hT, hst, hΦ⟩
    exact ⟨A, T, Φ, hA, ⟨hT, hst, Φ, hΦ⟩, hΦ, (exists_closes_iff g).2 hf⟩

/-- The condition on the reading map, tested by the measurable logarithm. -/
theorem read_iff {Λ : AnnularCut × ℂ → ℂ} (hΛ : ∀ J : AnnularCut, J.marked → ∀ w ∈ J.openStrip, value (J.logPoint w) = Λ (J, w))
    {I J : AnnularCut} (hI : I.marked) (hJ : J.marked) {f : Rd} : ReadE Λ I J.modulus J f ↔ IsRd I J f := by
  have key : MapsTo f (os J.modulus) (os I.modulus) → ((∀ w ∈ dns J.modulus, Λ (I, f w) = Λ (J, w)) ↔
      ∀ w ∈ os J.modulus, value (I.logPoint (f w)) = value (J.logPoint w)) := fun ho => by
    rw [comm_dense hI hJ f.continuous.continuousOn ho]
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    rw [hΛ I hI _ (ho hw.2), hΛ J hJ w hw.2]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨f.continuous.continuousOn, h1, h2, h3, (key h1).1 h4⟩,
    fun h => ⟨h.opn, h.cls, h.base, (key h.opn).2 h.comm⟩⟩

theorem subarc_short {C : Curve} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb1 : b ≤ 1) (hab : a ≤ b) : (C.part 0 a).subarc (C.part 0 b) := by
  have h : a / b ∈ unitInterval := ⟨div_nonneg ha hb.le, (div_le_one hb).2 hab⟩
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, a / b, ⟨h.1, h.2⟩, ?_⟩
  rw [N47_3Fin.part_part0 C ⟨hb.le, hb1⟩ h, mul_div_cancel₀ _ hb.ne']

/-- **The start along an edge line**, for the edge data `E` and the edge lines `K` at the field `h`. -/
theorem start_iff {Ω : Type} {p : PairParameters} {J : AnnularCut} {L : ℚ × ℚ → Curve} {K : ℚ × ℚ → Ω → Curve} {E : ℚ × ℚ → Set Ω} {h : Ω}
    (hK : ∀ i : ℚ × ℚ, (h ∈ E i ↔ Root79Line2.EdgeOk p J true (i.1,i.2,J.force)) ∧ K i h = L i) {C : Curve} :
    (∃ (c ε : ℚ) (b : ℝ), Root79Line2.EdgeOk p J true (c,ε,J.force) ∧ 0 < b ∧ b ≤ 1 ∧ (C.part 0 b).subarc (L (c,ε))) ↔ StartE K E h C := by
  constructor
  · rintro ⟨c, ε, b, ok, b0, b1, hs⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt b0
    refine ⟨(c,ε), k, (hK (c,ε)).1.2 ok, ?_⟩
    rw [(hK (c,ε)).2]
    exact N63_1Fin.subarc_trans (subarc_short (by positivity) b0 b1 hk.le) hs
  · rintro ⟨⟨c, ε⟩, k, hE, hs⟩
    rw [(hK (c,ε)).2] at hs
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact ⟨c, ε, 1 / ((k : ℝ) + 1), (hK (c,ε)).1.1 hE, by positivity, (div_le_one (by linarith)).2 hk, hs⟩

end IGBlueprint.Lib.N79_1Dlt
