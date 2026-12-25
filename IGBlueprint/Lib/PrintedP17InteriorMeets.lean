import IGBlueprint.Lib.PrintedP4K5Rule
import IGBlueprint.Lib.PrintedP4Domain

/-!
# Two lines from interior points obey the rule at every common point

For two flow lines of one field, started at interior points of a proper domain or of the
plane, the merging and crossing rule `Meets` holds at every pair of times at which the lines
are at the same place.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV.Domain

open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin

/-- The rule at every common point of two lines from interior points, in any proper domain
and in the plane. -/
theorem interior_meets (b : Background) (k : ℝ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray)
    (hg : SameField b k P z θ h γ) :
    ∀ᵐ x ∂P,
      let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i)
      ∀ i j : Fin 2, i ≠ j → ∀ s t, (a i).pairedAt (a j) s t → Meets k (a i) (a j) s t := by
  obtain ⟨hk, hfits, hprob, hh, hs⟩ := hg
  obtain ⟨U, m, g⟩ := b
  by_cases hU : U = ⊤
  · -- the plane
    have hbg : (⟨U, m, g⟩ : Background) = Background.plane (sd k).r := by
      rcases hfits.1 with ⟨-, hne, -⟩ | ⟨-, hm0, -⟩
      · exact absurd hU hne
      · have hg' : g = .turns (sd k).r := hfits.2.2 hU
        have hm' : m = 0 := hm0
        subst hU hm' hg'
        rfl
    cases hbg
    have h27 : N28_4Fin.Frozen27_5 := N27_5Closed.n27_5
    have h28 : N28_4Fin.Frozen28_2 := N28_2Proof.n28_2
    obtain ⟨-, ⟨F, hF⟩, -⟩ := N28_4Fin.graph28_3 h27 h28 hk
    have one : ∀ i : Fin 2, ∃ S, K5.Aligned k F (θ i) (z i) S ∧ ∀ᵐ x ∂P, γ x i = S (h x) := by
      intro i
      obtain ⟨S', -, -, h3⟩ := N28_4Fin.exists_sample (N28_4Fin.good hk) hF (z i) (θ i)
      obtain ⟨S, -, h1, h2⟩ := N28_4Fin.exists_ray_sample hk hF (θ i) (z i)
      have e1 := N28_4Fin.sample_eq hF h3 hh (hs i)
      have e2 := N28_4Fin.sample_eq hF h3
        (⟨aemeasurable_id, Measure.map_id⟩ : HasLawOn (plaw (sd k)) id (plaw (sd k))) h1
      have e3 : ∀ᵐ x ∂P, S (h x) = S' (h x) := by
        have e4 : ∀ᵐ g ∂P.map h, S g = S' g := by
          rw [hh.2]
          exact e2
        exact ae_of_ae_map hh.1 e4
      refine ⟨S, ⟨h1, h2⟩, ?_⟩
      filter_upwards [e1, e3] with x a c
      exact a.trans c.symm
    choose S hS hγ using one
    have all : ∀ᵐ g ∂plaw (sd k), ∀ i j : Fin 2, ∀ s t,
        (K5.pas k (θ i) (z i) (S i) g).pairedAt (K5.pas k (θ j) (z j) (S j) g) s t →
        MeetRule k (K5.pas k (θ i) (z i) (S i) g) (K5.pas k (θ j) (z j) (S j) g) s t := by
      filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
        K5.plane_local h27 h28 hk hF (hS i) (hS j)] with g hg i j s t hp
      obtain ⟨O, H, hL⟩ := hg i j s t hp
      exact K5.meetRule_of_local (N27_5.transfer hk hp hL)
    have all' : ∀ᵐ g ∂P.map h, ∀ i j : Fin 2, ∀ s t,
        (K5.pas k (θ i) (z i) (S i) g).pairedAt (K5.pas k (θ j) (z j) (S j) g) s t →
        MeetRule k (K5.pas k (θ i) (z i) (S i) g) (K5.pas k (θ j) (z j) (S j) g) s t := by
      rw [hh.2]
      exact all
    filter_upwards [ae_of_ae_map hh.1 all', ae_all_iff.2 hγ] with x hx hγx
    intro a i j _ s t hp
    have e : ∀ i, a i = K5.pas k (θ i) (z i) (S i) (h x) := by
      intro i
      show Passage.ray ⊤ (z i) (γ x i) k (θ i) = _
      rw [hγx i]
      rfl
    rw [e i, e j] at hp ⊢
    exact ⟨(hx i j s t hp).1, (hx i j s t hp).2.1⟩
  · -- a proper domain
    obtain ⟨hG, hm, hgauge⟩ : Greenian U ∧ Harmonic (points U) m ∧ g = .absolute := by
      rcases hfits.1 with ⟨hG, -, hm, hgauge⟩ | ⟨htop, -⟩
      · exact ⟨hG, hm, hgauge⟩
      · exact absurd htop hU
    subst hgauge
    have hh' : HasLawOn P h (gffLaw U m) := by
      have e : (⟨U, m, .absolute⟩ : Background).law = gffLaw U m := ite_eq_right hU
      exact ⟨hh.1, hh.2.trans e⟩
    filter_upwards [two_ray_rule hk z θ hG hU hfits.2.1 hm hh' hs] with x hx
    intro a i j hij s t hp
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨(hx s t hp).1.1, (hx s t hp).1.2.1⟩
    · have q := (hx t s ⟨hp.2.1, hp.1, hp.2.2.symm⟩).2
      exact ⟨q.1, q.2.1⟩
    · exact absurd rfl hij

end IGBlueprint.PrintedIV.Domain
