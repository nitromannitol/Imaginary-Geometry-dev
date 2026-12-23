import IGBlueprint.Lib.N80_5FinGrwNul
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1Lwc
import IGBlueprint.Lib.N79_1RayMember
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N22_1Fin

/-!
# Node 80.5, `GrowthVersion`: the grown cut is a Borel function of the cut, the level and the coded field

`growth_version`: exported from the proof of `joint_law_measurable` (`80.5/GrowRoot.lean`). `determined`, `turnSpec`, `rayExists`: three of its pieces, from the library.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.QMeas

open IGBlueprint IGBlueprint.Lib

/-- **The version**, under a finite law of good cuts and levels. -/
theorem growth_version (p : PairParameters) (hN : Nested p) (hD : DrivenLines p) (hG : Determined p)
    (hE : ∀ I : AnnularCut, GoodCut p I → ∀ s ∈ Ioo 0 I.modulus, I.grows p s (I.unselectedGrowth p s)) (hL : LawCode p) (hGw : GrowNullAt p)
    (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R] (hR : ∀ᵐ z ∂ R, GoodCut p z.1 ∧ z.2 ∈ Ioo 0 z.1.modulus) :
    ∃ G : (AnnularCut × ℝ) × N79_1Field.Code → AnnularCut, Measurable G ∧
      ∀ᵐ z ∂ R, ∀ᵐ h ∂z.1.gaussian p, G (z, N79_1Field.code z.1.window h) = z.1.unselectedGrowth p z.2 h := by
  classical
  by_cases hR0 : R = 0
  · subst hR0
    exact ⟨fun y => y.1.1, measurable_fst.comp measurable_fst, by simp⟩
  have : NeZero R := ⟨hR0⟩
  have : Nonempty AnnularCut := (Measure.nonempty_of_neZero R).map Prod.fst
  have hRg : ∀ᵐ z ∂ R, GoodCut p z.1 := hR.mono fun _ h => h.1
  obtain ⟨κ, hκ, hae, read⟩ := code_kernel p hL R hRg
  set e := MeasurableSpace.mapNatBool AnnularCut with hedef
  have he : MeasurableEmbedding e := (MeasurableSpace.measurable_mapNatBool AnnularCut).measurableEmbedding
    (MeasurableSpace.injective_mapNatBool AnnularCut)
  set B : ℕ → Set AnnularCut := fun n => e ⁻¹' {f | f n = true} with hBdef
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    he.measurable (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)
  choose T hT hTe using fun n => hGw R κ (hRg.and hae) (B n) (hB n)
  set G : (AnnularCut × ℝ) × N79_1Field.Code → AnnularCut :=
    fun y => he.invFun fun n => decide (y ∈ T n) with hGdef
  have hGm : Measurable G := by
    refine he.measurable_invFun.comp (measurable_pi_iff.2 fun n => measurable_to_bool ?_)
    have : (fun y => decide (y ∈ T n)) ⁻¹' {true} = T n := by ext y; simp
    rw [this]
    exact hT n
  refine ⟨G, hGm, ?_⟩
  filter_upwards [hR, hae, read, ae_all_iff.2 hTe] with z hz h1 hr hTz
  have huniq : ∀ᵐ h ∂z.1.gaussian p,
      z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
        ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h := by
    obtain ⟨-, hin, -⟩ := hE z.1 hz.1 z.2 hz.2
    filter_upwards [hin, hN z.1 hz.1.1 hz.1.2.1, hD z.1 hz.1.1 hz.1.2.1] with h h1 hn hd
    refine ⟨h1, fun J hJ => ?_⟩
    obtain ⟨A, hA, hc⟩ := hJ
    obtain ⟨A', hA', hc'⟩ := h1
    exact hG z.1 J _ h z.2 A A' hz.1.1 hz.1.2.1 hA hA' (hd A hA) (hd A' hA') (hn A A' hA hA') hc hc'
  have hux := hr (P := fun h _ => z.1.grownIn p h z.2 (z.1.unselectedGrowth p z.2 h) ∧
    ∀ J, z.1.grownIn p h z.2 J → J = z.1.unselectedGrowth p z.2 h) huniq
  have hGF : ∀ᵐ x ∂κ z, G (z, x) = z.1.unselectedGrowth p z.2 (N79_1Field.decode z.1.window x) := by
    filter_upwards [hux, ae_all_iff.2 hTz] with x ⟨hin, huq⟩ hx
    set F := z.1.unselectedGrowth p z.2 (N79_1Field.decode z.1.window x) with hF
    have : (fun n => decide ((z, x) ∈ T n)) = e F := by
      funext n
      have h2 : (z, x) ∈ T n ↔ e F n = true := by
        refine (hx n).trans ⟨?_, fun h => ⟨F, h, hin⟩⟩
        rintro ⟨J, hJB, hJ⟩
        exact huq J hJ ▸ hJB
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact h2
    show he.invFun (fun n => decide ((z, x) ∈ T n)) = F
    rw [this]
    exact he.leftInverse_invFun F
  rw [h1, (N79_1Field.embedding_code _).ae_map_iff] at hGF
  filter_upwards [hGF] with h hh
  rwa [N79_1Field.decode_code] at hh

/-! ### The pieces which the library has -/

theorem determined (p : PairParameters) : Determined p := fun I J J' h u A A' hI hs hA hA' hD hD' hc hJ hJ' =>
  QGrow.growth_det p I J J' h u A A' hI hs hA hA' hD hD' hc hJ hJ'

theorem turnSpec (p : PairParameters) : TurnSpec p := fun _ hI => ⟨_, N79_1Lwc.diskTurn_spec hI.1⟩

/-- The member of a disc, from 22.1 and 28.3 as they are proved. -/
theorem rayExists (p : PairParameters) (hp : p.good) : RayExists p := by
  intro c z δ η ε _ _ h1 h2 _ hz
  have hq : flowing p.q := hp.1
  rw [N79_1.points_disc] at hz
  have h1 : (δ : ℝ) < η := by exact_mod_cast h1
  have h2 : (η : ℝ) < ε := by exact_mod_cast h2
  have h0 : (0 : ℂ) ∈ Metric.ball (c - z) (δ : ℝ) := by
    rw [mem_ball_iff_norm] at hz ⊢
    simpa [norm_sub_rev] using hz
  have hδ : (0 : ℝ) < δ := Metric.pos_of_mem_ball h0
  have hpr : properData (around (win (Metric.ball c (ε : ℝ))) z) (fun _ => 0) := by
    rw [N79_1.around_disc]; exact N79_1.disc_properData (Metric.ball_subset_ball (h1.trans h2).le h0)
  have hVU : exitWindow (around (win (Metric.ball c (δ : ℝ))) z) (around (win (Metric.ball c (ε : ℝ))) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_exitWindow h0 (h1.trans h2)
  have hOU : exitWindow (around (win (Metric.ball c (η : ℝ))) z) (around (win (Metric.ball c (ε : ℝ))) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_exitWindow (Metric.ball_subset_ball h1.le h0) h2
  have hVO : insideCompactly (around (win (Metric.ball c (δ : ℝ))) z) (around (win (Metric.ball c (η : ℝ))) z) := by
    rw [N79_1.around_disc, N79_1.around_disc]; exact N79_1.disc_compactly _ hδ h1
  have hg := (N43_2Fin.frozen28_3 p.q 0 0 hq (N79_1.flow_zero hq)).2.2.1
  obtain ⟨_, f, hf, hae⟩ := (((N22_1Fin.n22_1_of _ (around (win (Metric.ball c (ε : ℝ))) z) (fun _ => 0)
    (N43_2Fin.frozen28_3 p.q 0 0 hq (N79_1.flow_zero hq)).1 hpr).1 _ hVU).2.2 _ hOU hVO).2 hg
  exact ⟨fun h => f (reduceField _ h), hf.comp (fun _ hs => hs), hae⟩

/-- `GrowNull` from the two pieces which are left. -/
theorem growNullAt (p : PairParameters) (hp : p.good) (hE : EdgeBorel p) (hGA : GrowthAnalytic) : GrowNullAt p :=
  growNull_of p (rayExists p hp) (turnSpec p) hE hGA

end IGBlueprint.QMeas
