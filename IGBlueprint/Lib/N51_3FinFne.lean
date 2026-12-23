import IGBlueprint.Lib.N51_3FinTwb
import IGBlueprint.Lib.N51_3FinPos
import IGBlueprint.Lib.CurveBorel

/-!
# Node 51.3: finitely many branches are enough at each scale

`Sfx S B`: at each scale there are finitely many labels such that every branch is small after it has left the branches to these labels.
`BTree.fine`: then finitely many branches are fine (`Twig.Fine`) at each scale.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc)

attribute [local instance] CurveBorel.sphMetric

variable {S : Set Sph} {B : Sph → Curve}

/-- **The branches have small suffixes.** -/
def Sfx (S : Set Sph) (B : Sph → Curve) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Set (Lab S), F.Finite ∧ ∀ (i : Lab S) (ℓ ℓ' : ℝ), 0 ≤ ℓ → 0 ≤ ℓ' → ℓ ≤ Lc (B i) → ℓ' ≤ Lc (B i) →
    (∀ g ∈ F, com B i g ≤ ℓ) → (∀ g ∈ F, com B i g ≤ ℓ') → dist (at' B i ℓ) (at' B i ℓ') ≤ ε

theorem bd_far : Tendsto bd (cocompact ℝ) (𝓝 (pt 0)) := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (cocompact ℝ) (cocompact ℂ) := Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact
  have h2 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
  have h3 : Tendsto exchange (𝓝 pole) (𝓝 (pt 0)) := by
    have := N17_2Rev.continuous_exchange.tendsto pole
    rwa [N17_2Ends.exchange_pole] at this
  exact h3.comp (h2.comp h1)

/-- The labels are dense. -/
theorem BTree.dns (h : BTree S B) (hd : frontier half ⊆ closure S) {a b : ℝ} (hab : a < b) : ∃ v : Lab S, sg v ∈ Ioo a b := by
  have h0 := bd_ne ((a + b) / 2)
  have h1 : ContinuousAt sg (bd ((a + b) / 2)) := Complex.continuous_re.continuousAt.comp (N59_2Fin.continuousAt_wc h0)
  have h2 : sg ⁻¹' Ioo a b ∈ 𝓝 (bd ((a + b) / 2)) := h1 (Ioo_mem_nhds (by rw [sg_bd]; linarith) (by rw [sg_bd]; linarith))
  have h3 : ({pt 0}ᶜ : Set Sph) ∈ 𝓝 (bd ((a + b) / 2)) := isOpen_compl_singleton.mem_nhds h0
  obtain ⟨v, hv, hvS⟩ := mem_closure_iff_nhds.1 (hd (bd_mem _)) _ (inter_mem h2 h3)
  exact ⟨⟨v, hvS, hv.2⟩, hv.1⟩

/-- Finitely many labels are a fine mesh of the boundary. -/
theorem BTree.mesh (h : BTree S B) (hd : frontier half ⊆ closure S) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set (Lab S), F.Finite ∧ ∀ x y : ℝ, (∀ q ∈ F, ¬ (x < sg q ∧ sg q < y) ∧ ¬ (y < sg q ∧ sg q < x)) → dist (bd x) (bd y) ≤ ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (cont_bd.uniformContinuous_of_tendsto_cocompact bd_far) ε hε
  obtain ⟨t, ht, hR⟩ := Filter.mem_cocompact.1 (bd_far (Metric.ball_mem_nhds (pt 0) (half_pos hε)))
  obtain ⟨R, hR'⟩ := ht.isBounded.subset_closedBall 0
  have far : ∀ x : ℝ, R < |x| → dist (bd x) (pt 0) < ε / 2 := fun x hx => hR fun hx' => by
    have := hR' hx'
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this; linarith
  have far2 : ∀ x y : ℝ, R < |x| → R < |y| → dist (bd x) (bd y) ≤ ε := fun x y h1 h2 => by
    linarith [dist_triangle_right (bd x) (bd y) (pt 0), far x h1, far y h2]
  have hc : ∀ k : ℤ, ∃ v : Lab S, sg v ∈ Ioo (k * (δ / 2)) ((k + 1) * (δ / 2)) := fun k => h.dns hd (by nlinarith)
  choose v hv using hc
  obtain ⟨M, hM⟩ := exists_int_gt ((|R| + 2 * δ) / (δ / 2) + 1)
  refine ⟨v '' (Icc (-M) M), (finite_Icc _ _).image _, ?_⟩
  have key : ∀ x y : ℝ, x < y → (∀ q ∈ v '' (Icc (-M) M), ¬ (x < sg q ∧ sg q < y)) → dist (bd x) (bd y) ≤ ε := by
    intro x y hxy hq
    by_cases h1 : y - x < δ
    · exact (hu (by rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith)]; exact h1)).le
    push Not at h1
    by_cases h2 : R < x
    · exact far2 x y (h2.trans_le (le_abs_self _)) ((h2.trans hxy).trans_le (le_abs_self _))
    by_cases h3 : y < -R
    · exact far2 x y ((show R < -x by linarith).trans_le (neg_le_abs _)) ((show R < -y by linarith).trans_le (neg_le_abs _))
    push Not at h2 h3
    exfalso
    have hR0 := abs_le.1 (le_refl |R|)
    obtain ⟨z, z1, z2, z3, z4⟩ : ∃ z, x ≤ z ∧ z + δ ≤ y ∧ -|R| - δ ≤ z ∧ z ≤ |R| := by
      refine ⟨max x (-|R| - δ), le_max_left _ _, ?_, le_max_right _ _, max_le (by linarith) (by linarith [abs_nonneg R])⟩
      rcases max_cases x (-|R| - δ) with h4 | h4 <;> linarith
    set k := ⌈z / (δ / 2)⌉ with hk
    have k1 : z ≤ k * (δ / 2) := (div_le_iff₀ (by linarith)).1 (Int.le_ceil _)
    have k2 : (k - 1) * (δ / 2) < z := (lt_div_iff₀ (by linarith)).1 (by
      have := Int.ceil_lt_add_one (z / (δ / 2)); rw [← hk] at this; linarith)
    have hM' : |R| + 2 * δ < (M - 1) * (δ / 2) := (div_lt_iff₀ (by linarith)).1 (by linarith)
    have hkM : k ∈ Icc (-M) M := by
      constructor
      · have : (-M : ℝ) ≤ k := by
          by_contra! h4
          nlinarith
        exact_mod_cast this
      · have : (k : ℝ) ≤ M := by
          by_contra! h4
          nlinarith
        exact_mod_cast this
    have h5 := hv k
    exact hq _ (mem_image_of_mem _ hkM) ⟨by linarith [h5.1], by nlinarith [h5.2]⟩
  intro x y hq
  rcases lt_trichotomy x y with h1 | rfl | h1
  · exact key x y h1 fun q hq' => (hq q hq').1
  · rw [dist_self]; exact hε.le
  · rw [dist_comm]; exact key y x h1 fun q hq' => (hq q hq').2

/-- The path in the length is continuous. -/
theorem at_cont (B : Sph → Curve) (v : Sph) : Continuous (at' B v) := (N17_2Window.continuous_run _).comp (continuous_id.div_const _)

/-- **At each scale finitely many branches are fine.** -/
theorem BTree.fine (h : BTree S B) (hp : pole ∈ S) (hd : frontier half ⊆ closure S) (hs : Sfx S B) (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Set (Lab S)) (η : ℝ), F.Finite ∧ (h.twig hp).Fine F (fun v ℓ => at' B v ℓ) bd ε η := by
  obtain ⟨F1, hF1, h1⟩ := hs ε hε
  obtain ⟨F2, hF2, h2⟩ := h.mesh hd hε
  set o : Lab S := ⟨pole, hp, fun e => OnePoint.infty_ne_coe _ e⟩ with ho
  set F : Set (Lab S) := insert o (F1 ∪ F2) with hF
  have hfin : F.Finite := (hF1.union hF2).insert _
  have e1 : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ f ∈ F, ∀ ℓ ℓ' : ℝ, 0 ≤ ℓ → ℓ ≤ ℓ' → ℓ' ≤ Lc (B f) → ℓ' - ℓ ≤ η → dist (at' B f ℓ) (at' B f ℓ') ≤ ε := by
    refine (eventually_all_finite hfin).2 fun f _ => ?_
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) (Lc (B f))) (at_cont B f).continuousOn
    obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη ℓ ℓ' h4 h5 h6 h7
    refine (h3 ℓ ⟨h4, h5.trans h6⟩ ℓ' ⟨h4.trans h5, h6⟩ ?_).le
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h5)]; exact h7.trans_lt hη.2
  have e2 : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ f ∈ F, ∀ q ∈ F, com B f q < Lc (B q) → η < Lc (B q) - com B f q := by
    refine (eventually_all_finite hfin).2 fun f _ => (eventually_all_finite hfin).2 fun q _ => ?_
    by_cases h3 : com B f q < Lc (B q)
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h3)] with η hη _ using hη.2
    · exact Eventually.of_forall fun η h4 => absurd h4 h3
  obtain ⟨η, h3, h4, hη⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
  refine ⟨F, η, hfin, hη, fun i j ℓ hℓ => h.at_congr hℓ, fun i => ?_, fun i j hij => ?_, fun i => ?_, h3, fun x y hq => ?_, h4⟩
  · show at' B i (Lc (B i)) = bd (sg i)
    rw [h.at_end, h.bd_sg]
  · obtain ⟨x, -, h5, -⟩ := h.fork' hp hij.1 hij.2
    show at' B i (com B i j) = bd (sg (at' B i (com B i j)))
    rw [h5, sg_bd]
  · obtain ⟨f, hf, hm⟩ := hfin.exists_maximalFor (fun g : Lab S => com B i g) F ⟨o, mem_insert _ _⟩
    have hm' : ∀ g ∈ F, com B i g ≤ com B i f := fun g hg => by
      rcases le_total (com B i g) (com B i f) with h5 | h5
      · exact h5
      · exact hm hg h5
    refine ⟨f, hf, hm', fun ℓ h5 h6 => ?_⟩
    have h7 := h.com_pos i f
    refine h1 i ℓ _ (h7.le.trans h5) h7.le h6 (h.com_le _ _) (fun g hg => (hm' g ?_).trans h5) (fun g hg => hm' g ?_)
    all_goals exact mem_insert_of_mem _ (Or.inl hg)
  · exact h2 x y fun q hq' => hq q (mem_insert_of_mem _ (Or.inr hq'))

end IGBlueprint.Lib.N51_3Fin
