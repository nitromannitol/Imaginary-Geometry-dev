import IGBlueprint.Lib.N63_1FinChn
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N63_1FinStp

/-!
# Node 63.1: a stretch through a visit

`thr_of`: a path whose interior stretches are pieces of rays, and which goes on along each ray at its contacts, follows one ray through each contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol)
open IGBlueprint.Lib.N28_4Fin (Ridge CR crv)

variable {ι : Type} {y : ι → ℝ → ℂ} {z : ι → ℂ} {A : Curve} {Ψ : SphereMap} {g : ℝ → ℂ} {p r T : ℝ}

/-- **The ray near an interior time.** -/
theorem cvd_near (hR : ∀ i, Ridge (y i) (z i)) (hC : Cvd A Ψ fun i => crv (y i) (z i)) (h0 : 0 ≤ p) (h1 : r ≤ 1)
    (hg : ∀ t ∈ Icc p r, Ψ (A.run t) = pt (g t)) (hc : ContinuousOn g (Icc p r)) (hi : InjOn g (Icc p r)) (hT : T ∈ Ioo p r)
    (hh : A.run T ∈ half) : ∃ i, ∃ u v, p < u ∧ u < T ∧ T < v ∧ v < r ∧ ∃ τ, Fol g (y i) u v τ := by
  have h2 : ∀ᶠ t in 𝓝 T, A.run t ∈ half ∧ t ∈ Ioo p r :=
    (((N17_2Window.continuous_run A).tendsto T).eventually (N36_2Fin.open_half.mem_nhds hh)).and (Ioo_mem_nhds hT.1 hT.2)
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1 h2
  rw [Real.ball_eq_Ioo] at H
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show T - ε < T by linarith)
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn a2
  obtain ⟨b', b3, b4⟩ := exists_between b2
  obtain ⟨c, c1, c2⟩ := exists_rat_btwn (show T < T + ε by linarith)
  obtain ⟨c', c3, c4⟩ := exists_between c1
  have m1 := (H a ⟨a1, by linarith⟩).2
  have m2 := (H c ⟨by linarith, c2⟩).2
  obtain ⟨i, hs⟩ := hC a b c (h0.trans_lt m1.1) (by exact_mod_cast b1) (by linarith) (m2.2.trans_le h1) (by
    rintro _ ⟨t, ht, rfl⟩; exact (H t ⟨a1.trans_le ht.1, ht.2.trans_lt c2⟩).1)
  have hsub : Icc (b : ℝ) c ⊆ Icc p r := Icc_subset_Icc (by linarith [m1.1]) m2.2.le
  obtain ⟨τ, hτ⟩ := cvd_fol (hR i) (show (b : ℝ) < c by linarith) (fun t ht => hg t (hsub ht)) (hc.mono hsub) (hi.mono hsub) hs b3 c4
  exact ⟨i, b', c', by linarith [m1.1], b4, c3, by linarith [m2.2], τ, hτ⟩

/-- **A stretch through a visit.** -/
theorem thr_of (hR : ∀ i, Ridge (y i) (z i)) (hr : ∀ i i' a b, y i a = y i' b → CR (y i) (y i') a b)
    (hC : Cvd A Ψ fun i => crv (y i) (z i)) (h0 : 0 ≤ p) (h1 : r ≤ 1)
    (hg : ∀ t ∈ Icc p r, Ψ (A.run t) = pt (g t)) (hc : ContinuousOn g (Icc p r)) (hi : InjOn g (Icc p r)) (hT : T ∈ Ioo p r)
    (hd : ∃ t ∈ Ioo p T, A.run t ∈ half)
    (hs : ∀ t ∈ Ioo p r, A.run t ∈ half ∨ ∀ i q σ, p ≤ q → q < t → Fol g (y i) q t σ → ∃ v > t, ∃ τ, τ t = σ t ∧ Fol g (y i) t v τ) :
    ∃ i, A.throughVisit T Ψ (crv (y i) (z i)) := by
  obtain ⟨q, hq, hqh⟩ := hd
  obtain ⟨i, u, v, u1, u2, u3, u4, τ, hτ⟩ := cvd_near hR hC h0 h1 hg hc hi ⟨hq.1, hq.2.trans hT.2⟩ hqh
  have hsub : Icc q r ⊆ Icc p r := Icc_subset_Icc hq.1.le le_rfl
  have key := fol_chain (g := g) (r := r) (a := τ q) (hR i) (hc.mono hsub) (hi.mono hsub) ⟨v, u3, u4, τ, rfl, hτ.mono' u2.le le_rfl⟩ fun t t1 t2 σ e hσ => by
    have ht : t ∈ Ioo p r := ⟨hq.1.trans t1, t2⟩
    rcases hs t ht with h | h
    · obtain ⟨i', u', v', w1, w2, w3, w4, τ', hτ'⟩ := cvd_near hR hC h0 h1 hg hc hi ht h
      obtain ⟨ρ, e1, hρ⟩ := fol_mat (hR i) (hR i') (hr i i') hσ hτ' t1 w2 w3
      exact ⟨v', w3, ρ, e1.trans e, hρ⟩
    · obtain ⟨v', w1, τ', e1, hτ'⟩ := h i q σ hq.1.le t1 hσ
      refine ⟨v', w1, _, ?_, fol_glue hσ hτ' e1.symm t1.le w1.le⟩
      simp only [ite_eq_left t1.le]; exact e
  obtain ⟨t, t1, t2⟩ := exists_between hT.2
  obtain ⟨σ, -, hσ⟩ := key t (hq.2.trans t1) t2
  have hsub' : Icc q t ⊆ Icc p r := Icc_subset_Icc hq.1.le t2.le
  exact ⟨i, q, ⟨h0.trans hq.1.le, hq.2⟩, t, ⟨t1, t2.le.trans h1⟩,
    fol_sub (hR i) (hq.2.trans t1).le (fun x hx => hg x (hsub' hx)) (hc.mono hsub') hσ⟩

end IGBlueprint.Lib.N63_1Fin
