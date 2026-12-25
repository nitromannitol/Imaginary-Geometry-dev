import IGBlueprint.Lib.PrintedP18Ray

/-!
# IG IV, Theorem 1.8: one more stop, and monotonicity in the drawn set

For the last sentence of the theorem: a list of stops with one more piece of a line from inside, with a
constant stop, satisfies the hypotheses again. A flow line from a tip stays one if the domain which is
left is larger.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N25_1Fin

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

theorem known_observed_comp {β γ : Type} [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    {X : Ω → β} {Y : Ω → γ} (g : γ → β) (hg : Measurable g) {E : Set Ω}
    (h : Known P (observed X) E) (e : ∀ ω, X ω = g (Y ω)) : Known P (observed Y) E := by
  obtain ⟨B, ⟨C, hC, rfl⟩, ha⟩ := h
  refine ⟨Y ⁻¹' (g ⁻¹' C), ⟨g ⁻¹' C, hg hC, rfl⟩, ?_⟩
  filter_upwards [ha] with ω hω
  rw [hω]
  show X ω ∈ C ↔ g (Y ω) ∈ C
  rw [e]

theorem known_const {β : Type} [MeasurableSpace β] {P : Measure Ω} (X : Ω → β) (c : Prop) :
    Known P (observed X) {_ω | c} := by
  by_cases hc : c
  · exact ⟨univ, ⟨univ, MeasurableSet.univ, preimage_univ⟩, ae_of_all _ fun _ => by simp [hc]⟩
  · exact ⟨∅, ⟨∅, MeasurableSet.empty, preimage_empty⟩, ae_of_all _ fun _ => by simp [hc]⟩

/-- One more piece of the line `i` from inside, with the constant stop `s`. -/
def Lines.addStop (S : Lines p q N Ω) (i : Fin q) (s : ℝ) : Lines p q (N + 1) Ω where
  k := S.k
  b := S.b
  h := S.h
  x := S.x
  φ := S.φ
  z := S.z
  θ := S.θ
  η := S.η
  ζ := S.ζ
  γ := S.γ
  ξ := Fin.snoc (α := fun _ => Fin p ⊕ Fin q) S.ξ (.inr i)
  σ := Fin.snoc (α := fun _ => Ω → ℝ≥0∞) S.σ (fun _ => 0)
  ρ := Fin.snoc (α := fun _ => Ω → EReal) S.ρ (fun _ => (s : EReal))
  zs := S.zs
  C := S.C

theorem addStop_shows (S : Lines p q N Ω) (i : Fin q) (s : ℝ) (j : Fin N) (ω : Ω) :
    (S.addStop i s).shows j.castSucc ω = S.shows j ω := by
  simp only [Lines.shows, Lines.addStop, Fin.snoc_castSucc]

theorem addStop_seen (S : Lines p q N Ω) (i : Fin q) (s : ℝ) (j : Fin N) (ω : Ω) :
    (S.addStop i s).seen j.castSucc ω = S.seen j ω := by
  simp only [Lines.seen, Lines.addStop, Fin.snoc_castSucc]

theorem addStop_others (S : Lines p q N Ω) (i : Fin q) (s : ℝ) (ω : Ω) :
    (S.addStop i s).others (.inr i) ω = S.others (.inr i) ω := by
  ext x
  simp only [Lines.others, mem_iUnion]
  constructor
  · rintro ⟨l, hl, hx⟩
    induction l using Fin.lastCases with
    | last => exact absurd (by simp [Lines.addStop]) hl
    | cast l =>
      rw [addStop_seen] at hx
      exact ⟨l, by simpa [Lines.addStop] using hl, hx⟩
  · rintro ⟨l, hl, hx⟩
    exact ⟨l.castSucc, by simpa [Lines.addStop] using hl, by rw [addStop_seen]; exact hx⟩

theorem addStop_rest_subset (S : Lines p q N Ω) (i : Fin q) (s : ℝ) (ω : Ω) :
    (S.addStop i s).rest ω ⊆ S.rest ω := by
  refine fun x hx => ⟨hx.1, fun h => hx.2 ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨j.castSucc, by rw [addStop_seen]; exact hj⟩

theorem addStop_legal {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} {P : Measure Ω}
    (S : Lines p q N Ω) (i : Fin q) (s : ℝ) (hS : S.legal Gap P) : (S.addStop i s).legal Gap P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hS
  -- the pieces before an old piece are the old ones
  let g : (j : Fin N) → ({l : Fin (N + 1) // l < j.castSucc} → Piece) → {l : Fin N // l < j} → Piece :=
    fun j y l => y ⟨l.1.castSucc, Fin.castSucc_lt_castSucc_iff.2 l.2⟩
  have hg : ∀ j, Measurable (g j) := fun j => measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hb : ∀ j ω, S.before j ω = g j ((S.addStop i s).before j.castSucc ω) := fun j ω =>
    funext fun l => (addStop_shows S i s l.1 ω).symm
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun j => ?_, fun j i' hj => ?_, fun j i' hj => ?_,
    fun j i' hj t => ?_, fun j i' hj t => ?_, h14, h15⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [Lines.addStop, Fin.snoc_last]
      exact ⟨aemeasurable_const, aemeasurable_const⟩
    | cast j =>
      simp only [Lines.addStop, Fin.snoc_castSucc]
      exact h9 j
  · induction j using Fin.lastCases with
    | last => simp [Lines.addStop] at hj
    | cast j =>
      simp only [Lines.addStop, Fin.snoc_castSucc] at hj ⊢
      exact h10 j i' hj
  · induction j using Fin.lastCases with
    | last =>
      have e : {ω | (S.addStop i s).ρ (Fin.last N) ω = ⊥} = {_ω : Ω | (s : EReal) = ⊥} := by
        simp only [Lines.addStop, Fin.snoc_last]
      rw [e]
      exact known_const _ _
    | cast j =>
      have e : {ω | (S.addStop i s).ρ j.castSucc ω = ⊥} = {ω | S.ρ j ω = ⊥} := by
        simp only [Lines.addStop, Fin.snoc_castSucc]
      have hj' : S.ξ j = .inr i' := by simpa [Lines.addStop] using hj
      rw [e]
      exact known_observed_comp (g j) (hg j) (h11 j i' hj') (hb j)
  · induction j using Fin.lastCases with
    | last => simp [Lines.addStop] at hj
    | cast j =>
      have e : {ω | (S.addStop i s).σ j.castSucc ω ≤ t} = {ω | S.σ j ω ≤ t} := by
        simp only [Lines.addStop, Fin.snoc_castSucc]
      have hj' : S.ξ j = .inl i' := by simpa [Lines.addStop] using hj
      rw [e]
      exact known_observed_comp (Prod.map (g j) id)
        (((hg j).comp measurable_fst).prodMk measurable_snd)
        (h12 j i' hj' t) (fun ω => Prod.ext (hb j ω) rfl)
  · induction j using Fin.lastCases with
    | last =>
      have e : {ω | (S.addStop i s).ρ (Fin.last N) ω ≤ (t : EReal)}
          = {_ω : Ω | (s : EReal) ≤ (t : EReal)} := by
        simp only [Lines.addStop, Fin.snoc_last]
      rw [e]
      exact known_const _ _
    | cast j =>
      have e : {ω | (S.addStop i s).ρ j.castSucc ω ≤ (t : EReal)} = {ω | S.ρ j ω ≤ (t : EReal)} := by
        simp only [Lines.addStop, Fin.snoc_castSucc]
      have hj' : S.ξ j = .inr i' := by simpa [Lines.addStop] using hj
      rw [e]
      exact known_observed_comp (Prod.map (g j) id)
        (((hg j).comp measurable_fst).prodMk measurable_snd)
        (h13 j i' hj' t) (fun ω => Prod.ext (hb j ω) rfl)

theorem fromTipRay_mono_rest {k θ : ℝ} {z : ℂ} {h : HField} {A : ℕ → Passage} {T Z Z' : Set ℂ}
    {γ Y : Ray} {s t : ℝ} (hZ : Z ⊆ Z') (F : FromTipRay k θ z h A T Z γ Y s t) :
    FromTipRay k θ z h A T Z' γ Y s t := by
  refine ⟨F.lt, F.regular, F.past, F.free, ?_, fun v h1 h2 => ?_⟩
  · exact Filter.Eventually.mono F.start fun j hj =>
      ⟨hj.1, hj.2.1, hj.2.2.1, fun w hw => hZ (hj.2.2.2.1 w hw), hj.2.2.2.2⟩
  · obtain ⟨n, a, c, p1, p2, p3, p4, p5, s', u, q1, q2, q3, q4⟩ := F.goes v h1 h2
    exact ⟨n, a, c, p1, p2, p3, p4, p5, s', u, q1, q2, fun w hw hws => hZ (q3 w hw hws), q4⟩

end IGBlueprint.PrintedIV.P18
