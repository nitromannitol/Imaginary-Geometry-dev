import IGBlueprint.Lib.PrintedP4K5Rule
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N28_4FinCanon
import IGBlueprint.S22
import IGBlueprint.S23

/-!
# Theorem 1.7 (arXiv 1302.4738), two flow lines from interior points: the rule at every meeting

It adds to `interaction_interior` the meetings which that statement leaves out: double points of one
line, and a meeting at the tip at a stopping time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N25_1Fin

variable {Ω : Type} [MeasurableSpace Ω]

/-- The rule at every paired time for two rays of one field in the whole plane. -/
private theorem every_plane {P : Measure Ω} {k : ℝ} (hk : flowing k) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) {h : Ω → Fld (Background.plane (sd k).r).U} {γ : Ω → Fin 2 → Ray}
    (hh : HasLawOn P h (plaw (sd k)))
    (hs : ∀ i, RaySample (.plane (sd k).r) (sd k) P (z i) (θ i) h fun x => γ x i) :
    ∀ᵐ x ∂P, ∀ i j : Fin 2, ∀ s t,
      let a := fun i => Passage.fromRay ⊤ (z i) (γ x i) (sd k) (θ i) 0
      (a i).pairedAt (a j) s t → MeetRule k (a i) (a j) s t := by
  have h27 : N28_4Fin.Frozen27_5 := N27_5Closed.n27_5
  have h28 : N28_4Fin.Frozen28_2 := N28_2Proof.n28_2
  obtain ⟨-, ⟨F, hF⟩, -⟩ := N28_4Fin.graph28_3 h27 h28 hk
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (plaw (sd k)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hS : ∀ i, ∃ S : PlaneField → Ray, K5.Aligned k F (θ i) (z i) S ∧
      ∀ᵐ x ∂P, γ x i = S (h x) := fun i => by
    obtain ⟨S, -, -, hpin⟩ := exists_sample (good hk) hF (z i) (θ i)
    obtain ⟨S', -, h1, h2⟩ := exists_ray_sample hk hF (θ i) (z i)
    refine ⟨S', ⟨h1, h2⟩, ?_⟩
    have e : ∀ᵐ y ∂plaw (sd k), S' y = S y := sample_eq hF hpin hid h1
    filter_upwards [sample_eq hF hpin hh (hs i), ae_of_ae_map hh.1 (by rw [hh.2]; exact e)]
      with x a b
    rw [a, b]
  choose S hA he using hS
  have hall : ∀ᵐ y ∂plaw (sd k), ∀ i j : Fin 2, ∀ s t,
      (K5.pas k (θ i) (z i) (S i) y).pairedAt (K5.pas k (θ j) (z j) (S j) y) s t →
        MeetRule k (K5.pas k (θ i) (z i) (S i) y) (K5.pas k (θ j) (z j) (S j) y) s t := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    filter_upwards [K5.plane_local h27 h28 hk hF (hA i) (hA j)] with y hy s t hp
    obtain ⟨O, H, hc⟩ := hy s t hp
    exact K5.meetRule_of_local (N27_5.transfer hk hp hc)
  filter_upwards [ae_of_ae_map hh.1 (by rw [hh.2]; exact hall), ae_all_iff.2 he] with x hx hex
  intro i j s t
  dsimp only
  rw [hex i, hex j]
  exact hx i j s t

/-- At every common point of two lines, whatever the visits are: if one line has come along the
other, they arrive and leave together; if not, the rule holds; and a line never leaves along the
stretch on which the other has come. The first clause of the conclusion says that every time of
a line is the middle of a simple arc, so that `pairedAt` is no restriction on the meeting. -/
theorem interaction_interior_every (b : Background) (k : ℝ) (P : Measure Ω) (z : Fin 2 → ℂ)
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hg : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i)
      (∀ i, ∀ s ∈ (a i).I, (a i).localArc s) ∧
      ∀ i j : Fin 2, i ≠ j → ∀ s t, (a i).pairedAt (a j) s t →
        ((a i).sameIn (a j) s t → (a i).matchedIn (a j) k s t ∧ (a i).matchedOut (a j) k s t) ∧
        (¬ (a i).sameIn (a j) s t → (a i).rule (a j) k s t) ∧
        ¬ ∃ u ∈ (a i).I, ∃ v ∈ (a j).I, s < u ∧ v < t ∧ (a i).piece s u = (a j).piece t v := by
  obtain ⟨hk, hfits, hprob, hh, hs⟩ := hg
  have := hprob
  have hp : (sd k).good := good hk
  have hfine : ∀ i, ∀ᵐ x ∂P, Fine (around b.U (z i)) (γ x i) := fun i =>
    N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits (hs i)
  have harc : ∀ᵐ x ∂P, ∀ i, ∀ s ∈ (Passage.ray b.U (z i) (γ x i) k (θ i)).I,
      (Passage.ray b.U (z i) (γ x i) k (θ i)).localArc s := by
    filter_upwards [ae_all_iff.2 hfine] with x hx i s hsI
    exact ((hx i).isPath (p := sd k) (θ := θ i) (j := 0)).arc s hsI
  have hrule : ∀ᵐ x ∂P, ∀ i j : Fin 2, i ≠ j → ∀ s t,
      let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i)
      (a i).pairedAt (a j) s t → MeetRule k (a i) (a j) s t := by
    rcases bg_cases hfits with ⟨hUt, U, m, rfl, hU, hm, hc⟩ | ⟨-, rfl⟩
    · have hlaw : HasLawOn P h (gffLaw U m) :=
        ⟨hh.1, hh.2.trans (ite_eq_right hUt : (Background.proper U m).law = gffLaw U m)⟩
      filter_upwards [two_ray_rule hk z θ hU hUt hc hm hlaw hs] with x hx i j hij s t
      intro a hpair
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact (hx s t hpair).1
      · exact (hx t s ⟨hpair.2.1, hpair.1, hpair.2.2.symm⟩).2
      · exact absurd rfl hij
    · filter_upwards [every_plane hk z θ hh hs] with x hx i j _ s t
      exact hx i j s t
  filter_upwards [harc, hrule] with x h1 h2
  exact ⟨h1, fun i j hij s t hpair => h2 i j hij s t hpair⟩


end IGBlueprint.PrintedIV
