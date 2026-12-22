import IGBlueprint.Lib.N10_9FinAs
import IGBlueprint.Lib.N10_9TsFinD

/-!
# Node 10.9: the good views, and the count of the sites

`gd_of`: two good middle paths with two good shields between them form a good view. `Sp.sparse`: from finite sets of sites to
injective lists.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd Btw)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem occ_rtp {f : I → Sph} {Λ : Finset ℝ} {g : ℝ} (h : Occ f (RtP Λ g)) : ∃ ℓ ∈ Λ, Occ f (Rt ℓ g) := by
  obtain ⟨s, u, t, h1, h2, ℓ, hℓ, h3⟩ := h
  exact ⟨ℓ, hℓ, s, u, t, h1, h2, h3⟩

theorem nr_mono {A A' δ δ' : ℝ} (hA : A ≤ A') (hδ : δ ≤ δ') (K : Set Sph) : OnP (NrP A δ K) ⊆ OnP (NrP A' δ' K) := by
  have key : NrP A δ K ⊆ NrP A' δ' K := fun p hp => ⟨wd_mono hA hp.1, hp.2.imp fun y hy => ⟨hy.1, hy.2.trans_le hδ⟩⟩
  exact fun x hx => ⟨key hx.1, key hx.2.1, key hx.2.2⟩

variable {κ : Type} {Q : Pr} {h A₃ δ₂ δM δ₀ : ℝ} {lam : κ → ℝ} {Z : Shields} {N : Curve}

theorem Mg.pm (H : Mg A₃ Q.A' Q.g δ₂ δM δ₀ Q.ρM lam h Z N) (hA : Q.A ≤ A₃) (hδ : Q.δ ≤ δ₂)
    (hΛ : ∀ ℓ ∈ Q.Λ, ∃ i, lam i = ℓ) : ¬ Occ (zm h N) (PM Q) := by
  intro ho
  rcases occ_union.1 ho with ho | ho
  · rcases occ_union.1 ho with ho | ho
    · refine H.lp (occ_mono ?_ ho)
      exact fun x hx => ⟨wd_mono hA hx.1, wd_mono hA hx.2.1, hx.2.2⟩
    · obtain ⟨ℓ, hℓ, h1⟩ := occ_rtp ho
      obtain ⟨i, rfl⟩ := hΛ ℓ hℓ
      exact H.rt i h1
  · exact H.fw (occ_zm.1 (occ_mono (nr_mono hA hδ _) ho))

/-- **Good views from good curves.** -/
theorem gd_of {z : Side → Prop} {M : Curve} {Z' : Shields} {δ₃ δ₄ : ℝ}
    (hM : Mg A₃ Q.A' Q.g δ₂ δM δ₀ Q.ρM lam h Z' M) (hN : Mg A₃ Q.A' Q.g δ₂ δM δ₀ Q.ρM lam h Z N) (hA : Q.A ≤ A₃)
    (hΛ : ∀ ℓ ∈ Q.Λ, ∃ i, lam i = ℓ) (h2 : Q.δ ≤ δ₂) (hm : Q.δ ≤ δM) (h0 : Q.δ ≤ δ₀) (h3 : Q.δ ≤ δ₃) (h4 : Q.δ ≤ δ₄)
    (hS : ∀ s, Sgd Q.A Q.A' Q.g δ₃ Q.ρS Q.r lam (z s) h s M (s.select Z.1 Z.2))
    (hfar : ∀ (s : Side) (t : I), zm h (s.select Z.1 Z.2) t ∉ NrP Q.A δ₄ (closure s.opp.physicalRay)) : Gd Q z h (M, Z, N) := by
  refine ⟨hM.pm hA h2 hΛ, hN.pm hA h2 hΛ, fun s ho => ?_, fun s => ?_, fun s => ?_, ?_⟩
  · rcases occ_union.1 ho with ho | ho
    · rcases occ_union.1 ho with ho | ho
      · exact (hS s).lp ho
      · obtain ⟨ℓ, hℓ, h1⟩ := occ_rtp ho
        obtain ⟨i, rfl⟩ := hΛ ℓ hℓ
        exact (hS s).rt i h1
    · have hw := (hS s).wl
      by_cases hz : z s
      · rw [ite_eq_left hz] at ho hw
        exact hw ho
      · rw [ite_eq_right hz] at ho hw
        obtain ⟨t, h5 | h5⟩ := occ_onP.1 ho
        · exact hfar s t ⟨h5.1, h5.2.imp fun y hy => ⟨hy.1, hy.2.trans_le h4⟩⟩
        · exact hw (occ_onP.2 ⟨t, h5⟩)
  · rintro ⟨t, t', b1, b2, b3⟩
    exact (hS s).ps ⟨t, t', wd_mono (by linarith) b1, wd_mono (by linarith) b2, b3.trans_le h3⟩
  · rintro ⟨t, t', b1, b2, b3⟩
    refine hN.nr (occ_onP.2 ⟨t, wd_mono hA b1, _, ⟨_, ?_, rfl⟩, b3.trans_le hm⟩)
    cases s
    · exact Or.inl (rep_tr _ _)
    · exact Or.inr (rep_tr _ _)
  · rintro ⟨t, t', b1, b2, b3⟩
    exact hN.ap ⟨t, t', wd_mono hA b1, wd_mono (by linarith) b2, b3.trans_le h0⟩

/-! ### Counting -/

section
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ℝ} {U : ι → Ω → Prop}

theorem Sp.comp (h : Sp μ θ U) {f : ι → ι} (hf : Function.Injective f) : Sp μ θ (fun i => U (f i)) := fun S => by
  have h1 := h (S.map ⟨f, hf⟩)
  rw [Finset.card_map] at h1
  refine (measure_mono ?_).trans h1
  intro ω hω i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
  exact hω j hj

theorem Sp.sparse (h : Sp μ θ U) (h0 : 0 ≤ θ) : Sparse μ θ U := fun n j hj => by
  have h1 := h (Finset.univ.map ⟨j, hj⟩)
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h1
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono ?_).trans h1)
  intro ω hω i hi
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hi
  exact hω a

end

/-- The curves of a view between two rows are chords. -/
theorem view_half {M N : Curve} {Z : Shields} (h1 : (M, Z) ∈ GP) (h2 : (N, Z) ∈ GP) :
    ∀ c ∈ ({M, Z.1, Z.2, N} : Set Curve), halfChord c := by
  rintro c (rfl | rfl | rfl | rfl)
  · exact h1.1.1.1
  · exact h1.1.2.chord
  · exact h1.2.2.chord
  · exact h2.1.1.1

end IGBlueprint.Lib.N10_9Fin
