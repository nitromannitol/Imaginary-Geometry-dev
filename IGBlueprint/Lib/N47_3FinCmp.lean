import IGBlueprint.Lib.N47_3FinGod
import IGBlueprint.Lib.N47_3FinTwo

/-!
# Node 47.3, `ContStep`: two good paths

`Good.tail`: two good paths with the same angles and the same tests which have a common piece before the first test agree from there on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead Restart Loaded arc_run side_or real_not_half)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)

local notation "𝕀" => unitInterval

/-- The flow step for the samples in `C`. -/
def FlowOn (C : Set Sample) (k : ℝ) : Prop :=
  ∀ (b : Steps) (g : HField) (r r' : ℝ) (S S' A B : Curve), A.Simple → B.Simple →
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, A.run t ∉ S.trace → B.run v ∉ S'.trace → Meet A B t v → ∀ y : ℝ,
      A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → 0 < σ.sign * (y - r') → ∀ q ∈ Ioc t 1, ∀ p ∈ Ioc v 1,
        (∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ b.changes) ∧
          Restart C k b g r S A σ u x q ∧ Restart C k b g r' S' B σ e x p) → Ahead A B t v

/-- Real points on one side of the root of the first path are on this side of the root of the second. -/
def Sided (r r' : ℝ) (q : Sph) : Prop := ∀ y : ℝ, q = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → 0 < σ.sign * (y - r')

variable {k : ℝ} {C : Set Sample} {b b' : Steps} {r r' : ℝ} {V V' : BoundaryPlan} {c c' : Outward} {ω : HField} {j N N' M M' : ℕ} {z : ℕ → ℂ}
  {i i' : BoundaryTurn} {τ₀ τ₁ σ υ τ₀' τ₁' σ' υ' t v : ℝ}

theorem Letter.simple (L : Letter k C b b' V r c ω z N j i τ₀ τ₁ M σ υ) : (hpth k r (hat V j i) c M).Simple := L.track.simple

/-- A time of a letter in the path on which the letter is held. -/
theorem Letter.time_in (hs : (hpth k r V c N).Simple) (L : Letter k C b b' V r c ω z N j i τ₀ τ₁ M σ υ) (ht : t ∈ Ioc τ₀ τ₁)
    (hp : (hpth k r V c N).run t ≠ pole) : ∃ t' ∈ Ioo σ 1, Pr (hpth k r V c N) (hpth k r (hat V j i) c M) t t' := by
  obtain ⟨t', -, h⟩ := L.pr'.down hs L.simple ⟨L.pr.mem.1.trans ht.1.le, ht.2⟩
  refine ⟨t', ⟨L.pr.lt hs h ht.1, lt_of_le_of_ne h.mem'.2 fun e => hp ?_⟩, h⟩
  rw [h.run, e]; exact L.track.finish

/-- The two paths compare the sides of their roots. -/
theorem letters_side (hk : flowing k) (hP : (hpth k r V c N).Simple) (hQ : (hpth k r' V' c' N').Simple)
    (L : Letter k C b b' V r c ω z N j i τ₀ τ₁ M σ υ) (L' : Letter k C b b' V' r' c' ω z N' j i' τ₀' τ₁' M' σ' υ') (hθ : i'.θ = i.θ)
    (ht : t ∈ Ioc τ₀ τ₁) (hv : v ∈ Ioc τ₀' τ₁') (hm : Meet (hpth k r V c N) (hpth k r' V' c' N') t v) : Sided r r' ((hpth k r V c N).run t) := by
  intro y hy s hs
  have hrun := hm.run
  obtain ⟨t', ht', h1⟩ := L.time_in hP ht (by rw [hy]; exact OnePoint.coe_ne_infty _)
  obtain ⟨v', hv', h2⟩ := L'.time_in hQ hv (by rw [← hrun, hy]; exact OnePoint.coe_ne_infty _)
  have hm' := (meet_pr hP L.simple hQ L'.simple hm h1 h2).on L.simple L'.simple L'.track.time.1 ht'.2.le hv'.2.le ht'.1 hv'.1
  exact side_on hk L.track (hθ ▸ L'.track) ht' hv' hm' (h1.run ▸ hy) hs

/-- Inside a letter. -/
theorem letters_inner (hk : flowing k) (hF : FlowOn C k) (hP : (hpth k r V c N).Simple) (hQ : (hpth k r' V' c' N').Simple)
    (L : Letter k C b b' V r c ω z N j i τ₀ τ₁ M σ υ) (L' : Letter k C b b' V' r' c' ω z N' j i' τ₀' τ₁' M' σ' υ') (hθ : i'.θ = i.θ)
    (hK : Keeps k i.θ b' z ω)
    (ht : t ∈ Ioo τ₀ τ₁) (hv : v ∈ Ioo τ₀' τ₁') (hm : Meet (hpth k r V c N) (hpth k r' V' c' N') t v) :
    Ahead (hpth k r V c N) (hpth k r' V' c' N') t v := by
  have hp : ∀ {t}, t ∈ Ioo τ₀ τ₁ → (hpth k r V c N).run t ≠ pole := by
    intro t ht h
    obtain ⟨t', ht', h1⟩ := L.pr'.down hP L.simple ⟨L.pr.mem.1.trans ht.1.le, ht.2.le⟩
    have h2 := h1.lt hP L.pr' ht.2
    have h3 := L.simple ⟨h1.mem'.1, h1.mem'.2⟩ ⟨zero_le_one, le_rfl⟩ (h1.run.symm.trans (h.trans L.track.finish.symm))
    linarith [L.pr'.mem'.2]
  have hrun := hm.run
  obtain ⟨t', ht', h1⟩ := L.time_in hP ⟨ht.1, ht.2.le⟩ (hp ht)
  obtain ⟨v', hv', h2⟩ := L'.time_in hQ ⟨hv.1, hv.2.le⟩ (by rw [← hrun]; exact hp ht)
  have hm' := meet_pr hP L.simple hQ L'.simple hm h1 h2
  have hm'' := hm'.on L.simple L'.simple L'.track.time.1 ht'.2.le hv'.2.le ht'.1 hv'.1
  refine ahead_pr hP L.simple hQ L'.simple ?_ h1 h2 L.pr' ht.2 L'.pr' hv.2
  have hT' : TrackOn C k i.θ b (shift ω (i.θ * chi k)) r' (stem r' c') (hpth k r' (hat V' j i') c' M') σ' := hθ ▸ L'.track
  have h01 := L.track.time.1
  have h02 := L'.track.time.1
  rcases N7_3Fin.closed_cases (L.track.sub ⟨t', ⟨h01.trans ht'.1.le, ht'.2.le⟩, rfl⟩) with h3 | h3 | ⟨y, h3⟩
  · exact inner_two hK L.simple L'.simple ⟨h01.trans_lt ht'.1, ht'.2⟩ ⟨h02.trans_lt hv'.1, hv'.2⟩ hm' h3 (L.ride t' ht' h3)
      (hθ ▸ L'.ride v' hv' (hm'.run ▸ h3))
  · exact absurd (h1.run.trans h3) (hp ht)
  · exact ahead_on hk L.track hT' (hF b _ r r' _ _ _ _ L.simple L'.simple) ht' hv' hm'' h3

/-- The start of a letter. -/
theorem letters_start {C₀ : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
    {Q : DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
    (hL : Loaded k C₀ G Q E) (hC : C ⊆ C₀) (hF : FlowOn C k) (hP : (hpth k r V c N).Simple) (hQ : (hpth k r' V' c' N').Simple)
    (L : Letter k C b b' V r c ω z N j i τ₀ τ₁ M σ υ) (L' : Letter k C b b' V' r' c' ω z N' j i' τ₀' τ₁' M' σ' υ') (hθ : i'.θ = i.θ)
    (h0 : 0 < τ₀) (h0' : 0 < τ₀') (h1 : τ₀ < τ₁) (h1' : τ₀' < τ₁') (hm : Meet (hpth k r V c N) (hpth k r' V' c' N') τ₀ τ₀')
    (hs : Sided r r' ((hpth k r V c N).run τ₀))
    (hw : (hpth k r V c N).run τ₀ ∈ half → ∀ s : Side,
      (turnW k (runOf k (after V c.log) c (fsg k V c j)).state.w (i.θ - (runOf k (after V c.log) c (fsg k V c j)).state.last)).cum s 0 =
      (turnW k (runOf k (after V' c'.log) c' (fsg k V' c' j)).state.w (i.θ - (runOf k (after V' c'.log) c' (fsg k V' c' j)).state.last)).cum s 0) :
    Ahead (hpth k r V c N) (hpth k r' V' c' N') τ₀ τ₀' := by
  have hm' := meet_pr hP L.simple hQ L'.simple hm L.pr L'.pr
  refine ahead_pr hP L.simple hQ L'.simple ?_ L.pr L'.pr L.pr' h1 L'.pr' h1'
  have pos : ∀ {A B : Curve} {x y : ℝ}, A.Simple → Pr A B x y → 0 < x → 0 < y := by
    intro A B x y hA h h0
    have h1 : Pr A B 0 0 := ⟨N43_4Fin.mem0, N43_4Fin.mem0, N59_1Fin.arc_point (arc_run h.eq).1⟩
    exact h1.lt hA h h0
  have p0 := pos hP L.pr h0
  have p0' := pos hQ L'.pr h0'
  have q1 : σ < 1 := L.track.time.2
  rcases N7_3Fin.closed_cases (L.track.sub ⟨σ, L.pr.mem', rfl⟩) with h3 | h3 | ⟨y, h3⟩
  · refine start_in hL hC L.run L'.run hθ L.live L.idx L.lt L'.live L'.idx L'.lt L.time L'.time p0 p0' hm' h3 fun s => ?_
    show (turnW k _ (i.θ - _)).cum s 0 = (turnW k _ (i.θ - _)).cum s 0
    rw [L.same, L'.same]
    exact hw (L.pr.run ▸ h3) s
  · have := L.simple L.pr.mem' ⟨zero_le_one, le_rfl⟩ (h3.trans L.track.finish.symm); linarith
  · have hT' : TrackOn C k i.θ b (shift ω (i.θ * chi k)) r' (stem r' c') (hpth k r' (hat V' j i') c' M') σ' := hθ ▸ L'.track
    obtain ⟨s, h4⟩ := side_or (y := y) (r := r) fun e => L.track.root σ ⟨p0, q1⟩ (e ▸ h3)
    exact start_on L.track hT' (hF b _ r r' _ _ _ _ L.simple L'.simple) hm' h3 h4 (hs y (L.pr.run.trans h3) s h4)

end IGBlueprint.Lib.N47_3Fin
