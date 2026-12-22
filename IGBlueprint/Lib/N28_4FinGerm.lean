import IGBlueprint.Lib.N28_4FinRule
import IGBlueprint.Lib.N28_4FinProp
import IGBlueprint.Lib.N27_3FinRule

/-!
# Node 28.4: germs of paths, transport of the contact rule, no crossing

`Germ x y s t`: near `s` the path `x` follows `y` near `t`. The contact rule `CR` only depends on
germs (`CR.germ`). Paths satisfying it at every common point do not cross (`cross_empty`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {x y v : ℝ → ℂ} {s t u : ℝ}

def Germ (x y : ℝ → ℂ) (s t : ℝ) : Prop :=
  ∃ ε > 0, ∃ σ : ℝ → ℝ, σ s = t ∧ Fol x y (s - ε) (s + ε) σ

theorem Germ.refl (x : ℝ → ℂ) (s : ℝ) : Germ x x s s :=
  ⟨1, one_pos, id, rfl, continuousOn_id, strictMonoOn_id, fun _ _ => rfl⟩

theorem Germ.pos (h : Germ x y s t) : y t = x s := by
  obtain ⟨ε, hε, σ, rfl, hσ⟩ := h
  exact hσ.pos s ⟨by linarith, by linarith⟩

theorem Germ.co (h : Germ x y s t) : Co x y s t := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  exact ⟨s + ε, by linarith, σ, h0, hσ.mono' (by linarith) le_rfl⟩

theorem Germ.co_neg (h : Germ x y s t) : Co (neg x) (neg y) (-s) (-t) := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  refine ⟨-(s - ε), by linarith, fun r => -σ (-r), by simp [h0], ?_⟩
  exact fol_neg (hσ.mono' (u' := s) le_rfl (by linarith))

theorem Germ.nhds (h : Germ x y s t) {p : ℂ → Prop} (hp : ∀ᶠ r in 𝓝 t, p (y r)) :
    ∀ᶠ r in 𝓝 s, p (x r) := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  have hN : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hc : Tendsto σ (𝓝 s) (𝓝 t) := by
    have := hσ.cont.continuousAt hN
    rwa [ContinuousAt, h0] at this
  filter_upwards [hc.eventually hp, hN] with r h1 h2
  rwa [hσ.pos r h2] at h1

theorem Germ.straight (h : Germ x y s t) {f : Flattening} (hf : f.straight (pass y) t) :
    f.straight (pass x) s := by
  obtain ⟨h1, h2, N, hN, hm, hr⟩ := hf
  refine ⟨h1, ?_, ?_⟩
  · show f.F (x s) = 0
    rw [← h.pos]; exact h2
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  have hJ : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hc : Tendsto σ (𝓝 s) (𝓝 t) := by
    have := hσ.cont.continuousAt hJ
    rwa [ContinuousAt, h0] at this
  have hp : ∀ r ∈ Icc (s - ε) (s + ε), (pass x).pos r = (pass y).pos (σ r) := fun r hr =>
    (hσ.pos r hr).symm
  refine ⟨Icc (s - ε) (s + ε) ∩ σ ⁻¹' N, inter_mem hJ (hc hN), fun a ha b hb hab => ?_,
    fun a ha => ?_⟩
  · show (f.F ((pass x).pos a)).re < (f.F ((pass x).pos b)).re
    rw [hp a ha.1, hp b hb.1]
    exact hm ha.2 hb.2 (hσ.mono ha.1 hb.1 hab)
  · rw [hp a ha.1]; exact hr _ ha.2

/-- The contact rule is a property of the two germs. -/
theorem CR.germ {x' y' : ℝ → ℂ} {s' t' : ℝ} (hx : Germ x x' s s') (hy : Germ y y' t t')
    (h : CR x' y' s' t') : CR x y s t := by
  refine ⟨fun h1 => ?_, ?_, fun h1 => ?_⟩
  · exact (hx.co.trans (h.keep ((hx.co_neg.symm.trans h1).trans hy.co_neg))).trans hy.co.symm
  · rcases h.side with h1 | ⟨e, f, hf, h1⟩
    · exact Or.inl ((hx.co.trans h1).trans hy.co.symm)
    · refine Or.inr ⟨e, f, hx.straight hf, ?_⟩
      exact hy.nhds (p := fun w => 0 ≤ -e.sign * (f.F w).im) h1
  · refine h.norev ((hx.co.symm.trans h1).trans ?_)
    exact hy.co_neg

/-- Paths which obey the contact rule at all their common points do not cross. -/
theorem cross_empty {a b : Passage}
    (h : ∀ s t, a.pos s = b.pos t → CR a.pos b.pos s t) : a.crossPairs b = ∅ := by
  refine eq_empty_of_forall_notMem fun q ⟨e, hp, f, hf, h1, h2⟩ => ?_
  obtain ⟨s, t⟩ := q
  have hsw : ∀ r, f.height e.opp b r = -f.height e b r := fun r => by
    unfold Flattening.height; cases e <;> simp [Side.opp, Side.sign]
  rcases (h s t hp.2.2).side with h3 | ⟨e', f', hf', h3⟩
  · -- after `t` the second path runs on the first one
    obtain ⟨u, hu, σ, h0, hσ⟩ := h3.symm
    obtain ⟨-, -, N, hN, -, hr⟩ := hf
    have hc : Tendsto σ (𝓝[>] t) (𝓝 s) := by
      have h4 := hσ.cont t ⟨le_rfl, hu.le⟩
      rw [ContinuousWithinAt, h0] at h4
      exact h4.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hu)
        Ioc_subset_Icc_self))
    refine h2 ?_
    filter_upwards [hc hN, Ioc_mem_nhdsGT hu] with r h4 h5
    have h6 : f.height e.opp b r = 0 := by
      unfold Flattening.height
      rw [← hσ.pos r ⟨h5.1.le, h5.2⟩, hr _ h4, mul_zero]
    rw [h6]; exact lt_irrefl _
  · have h4 := N27_3Fin.height_congr hf hf' hp e
    have h4' := N27_3Fin.height_congr hf hf' hp e.opp
    have hsw' : ∀ r, f'.height e.opp b r = -f'.height e b r := fun r => by
      unfold Flattening.height; cases e <;> simp [Side.opp, Side.sign]
    have h3' : ∀ᶠ r in 𝓝 t, 0 ≤ f'.height e' b r := h3
    rcases eq_or_ne e' e with rfl | hne
    · refine h2 ?_
      filter_upwards [nhdsWithin_le_nhds h3', nhdsWithin_le_nhds h4'] with r h5 h6 h7
      have := h6.1 h7
      rw [hsw'] at this; linarith
    · have he : e' = e.opp := by cases e <;> cases e' <;> simp_all [Side.opp]
      subst he
      refine h1 ?_
      filter_upwards [nhdsWithin_le_nhds h3', nhdsWithin_le_nhds h4] with r h5 h6 h7
      have := h6.1 h7
      rw [hsw'] at h5; linarith

/-- An order isomorphism of initial times gives germs in the interior. -/
theorem germ_of_iso {T T' : ℝ} (e : Iic T ≃o Iic T') (h : ∀ r : Iic T, y (e r) = x r)
    (r : Iic T) (hr : (r : ℝ) < T) : Germ x y r (e r) := by
  classical
  set ε := (T - r) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  let σ : ℝ → ℝ := fun q => if hq : q ≤ T then ((e ⟨q, hq⟩ : Iic T') : ℝ) else 0
  have hσ : ∀ q (hq : q ≤ T), σ q = ((e ⟨q, hq⟩ : Iic T') : ℝ) := fun q hq => dite_eq_left hq
  have hle : ∀ q ∈ Icc ((r : ℝ) - ε) (r + ε), q ≤ T := fun q hq => by
    have := hq.2; rw [hε] at this; linarith
  refine ⟨ε, hε0, σ, hσ _ r.2, ?_, fun a ha b hb hab => ?_, fun q hq => ?_⟩
  · have h1 : ContinuousOn σ (Iic T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (Iic T).domRestrict σ = fun q => ((e q : Iic T') : ℝ) := by
        funext q; exact hσ q q.2
      rw [this]
      exact continuous_subtype_val.comp e.continuous
    exact h1.mono fun q hq => hle q hq
  · rw [hσ a (hle a ha), hσ b (hle b hb)]
    exact e.strictMono (show (⟨a, _⟩ : Iic T) < ⟨b, _⟩ from hab)
  · rw [hσ q (hle q hq)]; exact h ⟨q, hle q hq⟩

end IGBlueprint.Lib.N28_4Fin
