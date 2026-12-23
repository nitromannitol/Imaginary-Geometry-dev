import IGBlueprint.Lib.N79_1RulRaiFit

/-!
# `RailStepOf` and `SureStep`: the number of whole turns does not change along the line

`level_run`: if each time in `(0,1)` has a number, the number near time 0 is 0, and each time interval has a chart on one side of the
line, then the number is 0 everywhere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Rai

open IGBlueprint IGBlueprint.Lib.N79_1Rul
open IGBlueprint.Lib.N79_1RulOrd (Graph graph_of)
open IGBlueprint.Lib.N79_1Cross (ext)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {M : ℝ} {W : ℂ} {e : Side} {s : Bool} {u v u' v' r r' : ℝ} {f : ℂ → ℂ}
  {g : ℂ → ℝ} {n n' : ℤ}

theorem half_mono (h : r' ≤ r) : halfDisk r' ⊆ halfDisk r := fun _ hz => ⟨hz.1, Metric.ball_subset_ball h hz.2⟩

/-- A smaller half disk, over other times. -/
theorem Bank.shrink (b : Bank I A e u v r f) (h0 : 0 < r') (h : r' ≤ r)
    (hs : ∀ x ∈ Icc (-r') r', ∃ s ∈ Ioo u' v', f (x : ℝ) = value (A.run s)) : Bank I A e u' v' r' f := by
  obtain ⟨-, h2, h3, h4, h5, -, h7⟩ := b
  have hI : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) h
  exact ⟨h0, h2.mono (closure_mono (half_mono h)), h3.mono (closure_mono (half_mono h)), h4.mono (half_mono h),
    h5.mono_left (half_mono h), hs, fun x hx y hy => h7 x (hI hx) y (hI hy)⟩

theorem Bank.wider (b : Bank I A e u v r f) (h : u' ≤ u) (h' : v ≤ v') : Bank I A e u' v' r f :=
  b.shrink b.1 le_rfl fun x hx => by
    obtain ⟨s, hs, e⟩ := b.2.2.2.2.2.1 x hx
    exact ⟨s, ⟨h.trans_lt hs.1, hs.2.trans_le h'⟩, e⟩

theorem Fit.shrink {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} (b : Fit I A e r f T a) (h : r' ≤ r) : Fit I A e r' f T a := by
  have hI : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) h
  exact ⟨N27_3Fin.pairLift_mono b.1 (closure_mono (half_mono h)), fun z hz => b.2.1 z (half_mono h hz),
    fun x hx y hy => b.2.2 x (hI hx) y (hI hy)⟩

theorem Level.mono (h : Level p I s A g u v n) (h1 : u ≤ u') (h2 : v' ≤ v) : Level p I s A g u' v' n :=
  fun e r f T a b F => h e r f T a (b.wider h1 h2) F

instance neBot_zero : NeBot (𝓝[H] (0 : ℂ)) := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h3 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h3]; exact le_refl (0 : ℝ)

/-- Two numbers over the same times are equal if some side of the line has a chart there. -/
theorem level_unique (hq : 0 < chi p.q) (G : Graph M A W) (hu : 0 ≤ u) (hv : v ≤ 1) (h : Level p I s A g u v n)
    (h' : Level p I s A g u v n') (hb : ∃ (e : Side) (r : ℝ) (f : ℂ → ℂ), Bank I A e u v r f) : n = n' := by
  obtain ⟨e, r, f, b⟩ := hb
  obtain ⟨T, a, F⟩ := exists_fit G hu hv b
  have h1 := tendsto_nhds_unique (h e r f T a b F) (h' e r f T a b F)
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have h2 : (n : ℝ) = n' := mul_left_cancel₀ hT.ne' (mul_left_cancel₀ hq.ne' (add_left_cancel h1))
  exact_mod_cast h2

theorem g_emb (G : Graph M A W) : Topology.IsClosedEmbedding (ext A) := by
  have h1 : Tendsto (fun t => ‖ext A t‖) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · exact tendsto_atTop_mono (fun t => (abs_le.1 (Complex.abs_re_le_norm (ext A t))).1 |> fun h => by
        show -(ext A t).re ≤ _; linarith) (tendsto_neg_atBot_atTop.comp G.proper.lo)
    · exact tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm (ext A t))) G.proper.hi
  have h2 : Tendsto (ext A) (cocompact ℝ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)]
    exact tendsto_norm_atTop_iff_cobounded.1 h1
  exact .of_continuous_injective_isClosedMap G.proper.cont G.proper.inj (isProperMap_iff_tendsto_cocompact.2 ⟨G.proper.cont, h2⟩).isClosedMap

/-- **The number along the line.** -/
theorem level_run (hq : 0 < chi p.q) (G : Graph M A W)
    (hc : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (u v : ℝ) (n : ℤ), 0 ≤ u ∧ u < t ∧ t < v ∧ v ≤ 1 ∧ Level p I s A g u v n)
    (h0 : ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ Level p I s A g 0 v 0)
    (hb : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ (e : Side) (r : ℝ) (f : ℂ → ℂ), Bank I A e u v r f) :
    Level p I s A g 0 1 0 := by
  choose! U V N h1 h2 h3 h4 h5 using hc
  have key : ∀ (t : ℝ), t ∈ Ioo (0 : ℝ) 1 → ∀ (u v : ℝ) (n : ℤ), 0 ≤ u → v ≤ 1 → u < t → t < v → Level p I s A g u v n → n = N t := by
    intro t ht u v n hu hv hut htv hl
    refine level_unique hq G (u := max u (U t)) (v := min v (V t)) (le_max_of_le_left hu) (min_le_of_left_le hv)
      (hl.mono (le_max_left _ _) (min_le_left _ _)) ((h5 t ht).mono (le_max_right _ _) (min_le_right _ _)) ?_
    exact hb _ _ (le_max_of_le_left hu) ((max_lt hut (h2 t ht)).trans (lt_min htv (h3 t ht))) (min_le_of_left_le hv)
  have hcont : ContinuousOn N (Ioo 0 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := N t)).congr ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, Ioo_mem_nhds (h2 t ht) (h3 t ht)] with x hx hx'
    exact key x hx _ _ _ (h1 t ht) (h4 t ht) hx'.1 hx'.2 (h5 t ht)
  have hN : ∀ t ∈ Ioo (0 : ℝ) 1, N t = 0 := by
    obtain ⟨w, hw, hw1, hl⟩ := h0
    have h6 : w / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    intro t ht
    rw [isPreconnected_Ioo.constant hcont ht h6]
    exact (key _ h6 0 w 0 le_rfl hw1 h6.1 (by linarith) hl).symm
  intro e r f T a b F
  have hr := b.1
  obtain ⟨t, ht, hft⟩ := b.2.2.2.2.2.1 0 ⟨by linarith, hr.le⟩
  have hq' : Topology.IsClosedEmbedding (ext A) := g_emb G
  have h6 : Ioo (U t) (V t) ∈ 𝓝 t := Ioo_mem_nhds (h2 t ht) (h3 t ht)
  rw [hq'.isEmbedding.nhds_eq_comap, mem_comap] at h6
  obtain ⟨O, hO, hOs⟩ := h6
  rw [Graph.ext_mid ⟨ht.1.le, ht.2.le⟩, ← hft] at hO
  have h7 : Tendsto (fun x : ℝ => f (x : ℝ)) (𝓝[Icc (-r) r] 0) (𝓝 (f ((0 : ℝ) : ℂ))) :=
    ((b.2.1 _ (real_mem hr ⟨by linarith, hr.le⟩)).comp Complex.continuous_ofReal.continuousWithinAt fun x hx => real_mem hr hx).tendsto
  have h8 : ∀ᶠ x : ℝ in 𝓝 0, f (x : ℝ) ∈ O := by
    have h9 : 𝓝[Icc (-r) r] (0 : ℝ) = 𝓝 0 := nhdsWithin_eq_nhds.2 (Icc_mem_nhds (by linarith) hr)
    rw [h9] at h7
    exact h7 hO
  obtain ⟨δ, hδ, h9⟩ := Metric.eventually_nhds_iff.1 h8
  have hr' : 0 < min r (δ / 2) := lt_min hr (by linarith)
  have b' : Bank I A e (U t) (V t) (min r (δ / 2)) f := b.shrink hr' (min_le_left _ _) fun x hx => by
    have h10 : |x| ≤ min r (δ / 2) := abs_le.2 hx
    obtain ⟨t', ht', e'⟩ := b.2.2.2.2.2.1 x (abs_le.1 (h10.trans (min_le_left _ _)))
    refine ⟨t', hOs ?_, e'⟩
    show ext A t' ∈ O
    rw [Graph.ext_mid ⟨ht'.1.le, ht'.2.le⟩, ← e']
    exact h9 (by rw [Real.dist_eq, sub_zero]; linarith [h10.trans (min_le_right _ _)])
  have h10 := h5 t ht e _ f T a b' (F.shrink (min_le_left _ _))
  rwa [hN t ht] at h10

end IGBlueprint.Lib.N79_1Rul.Rai
