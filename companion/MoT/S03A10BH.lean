import MoT.S03A10BG
import MoT.S03A10BF

/-!
# 3.A10c: the rule for marked fields on the plane (text Lemma 3.3, `05-field.tex` 481-491)

One countable family of tests, dense in every open set (`exists_dense`). `Fine p f`: the values of `f` on the tests cut off at the marks `p`
tend to the values on the tests. The fine pairs `(p, f)` are a Borel set, and on it `(p, f)` is determined by `p` and the values of `f` on
the tests with support off the marks. So the inverse is one Borel rule for all positions of the marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A10B

open MoT.Anc MoT.Sk03 MoT.S03S2 IGBlueprint.Lib.N2_3

/-- Countably many tests which decide on every open set. -/
theorem exists_dense : ∃ e : (ℕ × ℕ) × ℕ × ℕ → PlaneTest, ∀ (W : Window) (f g : PlaneField),
    (∀ i, tsupport (e i) ⊆ points W → f (e i) = g (e i)) → ∀ φ : PlaneTest, tsupport φ ⊆ points W → f φ = g φ := by
  let d : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let B : ℕ × ℕ → Window := fun j => ballW (d j.1) (1 / ((j.2 : ℝ) + 1))
  choose e he using fun j => exists_sep (B j)
  refine ⟨fun i => asTest ⊤ (e i.1 i.2), fun W f g h φ hφ => ?_⟩
  have h1 : ∀ j, B j ≤ W → restrictField (B j) f = restrictField (B j) g := fun j hj => he j _ _ fun i => by
    rw [S03F1.restrict_eval le_top, S03F1.restrict_eval le_top]
    exact h (j, i) (by rw [plane_coe]; exact (e j i).tsupport_subset.trans hj)
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨ε, hε, hεW⟩ := hK.exists_cthickening_subset_open W.isOpen hφ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
  obtain ⟨I, τ, hI, hsum⟩ := split_test φ (half_pos hk0)
  have h2 : ∀ p ∈ I, f (asTest ⊤ (τ p)) = g (asTest ⊤ (τ p)) := fun p hp => by
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt p (half_pos hk0)
    have hn' : dist p (d n) < 1 / ((k : ℝ) + 1) / 2 := hn
    have hsub : ballW p (1 / ((k : ℝ) + 1) / 2) ≤ B (n, k) := fun z hz => by
      have h3 : dist z p < 1 / ((k : ℝ) + 1) / 2 := hz
      have h4 := dist_triangle z p (d n)
      show dist z (d n) < 1 / ((k : ℝ) + 1)
      linarith
    have hBW : B (n, k) ≤ W := fun z hz => hεW (Metric.mem_cthickening_of_dist_le z p ε _ (hI p hp) (by
      have h3 : dist z (d n) < 1 / ((k : ℝ) + 1) := hz
      have h4 := dist_triangle_right z p (d n)
      linarith))
    have h5 := congrArg (fun F : Fld (B (n, k)) => F (asTest (B (n, k)) (τ p))) (h1 _ hBW)
    simp only [S03F1.restrict_eval le_top] at h5
    have h6 : asTest ⊤ (asTest (B (n, k)) (τ p)) = asTest ⊤ (τ p) := by
      ext z; rw [S03F1.asTest_apply le_top, S03F1.asTest_apply le_top, S03F1.asTest_apply hsub]
    rwa [h6] at h5
  have h7 : φ = ∑ p ∈ I, asTest ⊤ (τ p) := by
    ext w
    rw [sum_app, hsum w]
    exact Finset.sum_congr rfl fun p _ => (S03F1.asTest_apply le_top _ w).symm
  rw [h7, map_sum, map_sum]
  exact Finset.sum_congr rfl h2

variable {n : ℕ}

theorem meas_patch_top {S : Type} [MeasurableSpace S] {f : S → PlaneField} (hf : Measurable f) :
    Measurable fun s => (⟨⊤, f s⟩ : Patch) := by
  refine measurable_patch_iff.2 ⟨measurable_const, fun φ => ?_⟩
  have e : (fun s => (⟨⊤, f s⟩ : Patch).read φ) = fun s => f s φ := by
    funext s
    unfold Patch.read
    simp [points, asTest_self]
  rw [e]
  exact (meas_app φ).comp hf

/-- The value on the cut test is Borel in the marks and the field. -/
theorem meas_cut (φ : PlaneTest) (k : ℕ) : Measurable fun q : (Fin n → ℂ) × PlaneField => q.2 (cutT φ k q.1) := by
  have h1 := S05M6.meas_eval (Ω := (Fin n → ℂ) × PlaneField) (q := fun q => ⟨⊤, q.2⟩) (T := fun q => cutT φ k q.1)
    (meas_patch_top measurable_snd) (fun z => ?_) fun _ => subset_univ _
  · simpa only [asTest_self] using h1
  · show Measurable fun q : (Fin n → ℂ) × PlaneField => φ z * ∏ i, (1 - eta k (q.1 i) z)
    refine measurable_const.mul (Finset.measurable_prod _ fun i _ => measurable_const.sub ?_)
    have hc : Continuous fun w : ℂ => eta k w z :=
      (bmp.contDiff (n := 0)).continuous.comp (by fun_prop : Continuous fun w : ℂ => (2 : ℝ) ^ k • (z - w))
    exact hc.measurable.comp ((measurable_pi_apply i).comp measurable_fst)

theorem supp_off (φ : PlaneTest) (p : Fin n → ℂ) : tsupport φ ⊆ points (offMarks p) ↔ ∀ i, p i ∉ tsupport φ := by
  rw [S03S2A.points_offMarks]
  exact ⟨fun h i hi => h hi ⟨i, rfl⟩, fun h w hw ⟨i, hi⟩ => h i (hi ▸ hw)⟩

theorem meas_supp_off (φ : PlaneTest) : MeasurableSet {p : Fin n → ℂ | tsupport φ ⊆ points (offMarks p)} := by
  simp only [supp_off]
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply (X := fun _ : Fin n => ℂ) i) (isClosed_tsupport φ).measurableSet.compl

theorem rule_marked_aux {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n : ℕ) : ∃ Rec : (Fin n → ℂ) × Measure ℂ → PlaneField, Measurable Rec ∧
    ∀ (p : Fin n → ℂ) (μ : Measure PlaneField), MarkedGFF p μ → ∀ (Γ : Type) (_ : MeasurableSpace Γ) (ν : Measure Γ) (_ : SFinite ν)
      (a b : Γ → ℂ), Measurable a → Measurable b → (∀ g, a g ≠ 0) →
        ∀ᵐ h ∂μ, ∀ᵐ g ∂ν, Rec (markedArea γ (backMarks (a g) (b g) p) (chg γ ⊤ (simil (a g) (b g)) h)) =
          chg γ ⊤ (simil (a g) (b g)) h := by
  obtain ⟨e, he⟩ := exists_dense
  choose L hL hread using fun i => test_read hγ (e i)
  let G : Set ((Fin n → ℂ) × PlaneField) := {q | ∀ i, Tendsto (fun k => q.2 (cutT (e i) k q.1)) atTop (𝓝 (q.2 (e i)))}
  have hG : MeasurableSet G := by
    have e1 : G = ⋂ i, {q | Tendsto (fun k => q.2 (cutT (e i) k q.1)) atTop (𝓝 (q.2 (e i)))} := ofPred_forall _
    rw [e1]
    exact MeasurableSet.iInter fun i => measurableSet_tendsto_fun (fun k => meas_cut (e i) k) ((meas_app (e i)).comp measurable_snd)
  let E : G → (Fin n → ℂ) × ((ℕ × ℕ) × ℕ × ℕ → ℝ) := fun q =>
    (q.1.1, fun i => if tsupport (e i) ⊆ points (offMarks q.1.1) then q.1.2 (e i) else 0)
  have hE : Measurable E := by
    refine (measurable_fst.comp measurable_subtype_coe).prodMk (measurable_pi_iff.2 fun i => ?_)
    exact Measurable.ite ((measurable_fst.comp measurable_subtype_coe) (meas_supp_off (e i)))
      ((meas_app (e i)).comp (measurable_snd.comp measurable_subtype_coe)) measurable_const
  have hEi : Function.Injective E := by
    rintro ⟨⟨p, f⟩, hf⟩ ⟨⟨p', f'⟩, hf'⟩ h
    obtain rfl : p = p' := congrArg Prod.fst h
    have h1 : ∀ φ : PlaneTest, tsupport φ ⊆ points (offMarks p) → f φ = f' φ := he (offMarks p) f f' fun i hi => by
      have := congrFun (congrArg Prod.snd h) i
      simpa only [E, ite_eq_left hi] using this
    have h2 : ∀ i, f (e i) = f' (e i) := fun i =>
      tendsto_nhds_unique (hf i) ((hf' i).congr fun k => (h1 _ (cutT_supp (e i) k p)).symm)
    have h3 : f = f' := fext fun φ => he ⊤ f f' (fun i _ => h2 i) φ (subset_univ _)
    subst h3; rfl
  have : StandardBorelSpace G := hG.standardBorel
  have hemb : MeasurableEmbedding E := hE.measurableEmbedding hEi
  obtain ⟨R, hR, hRE⟩ := hemb.exists_measurable_extend (g := fun q : G => q.1.2) (measurable_snd.comp measurable_subtype_coe)
    fun _ => ⟨0⟩
  refine ⟨fun q => R (q.1, fun i => if tsupport (e i) ⊆ points (offMarks q.1) then L i q.2 else 0),
    hR.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      Measurable.ite (measurable_fst (meas_supp_off (e i))) ((hL i).comp measurable_snd) measurable_const)),
    fun p μ hμ Γ _ ν _ a b ha hb ha0 => ?_⟩
  have hp' : ∀ i, Measurable fun g => backMarks (a g) (b g) p i := fun i => (measurable_const.sub hb).div ha
  have hc : ∀ g, Conf (simil (a g) (b g)) (offMarks (backMarks (a g) (b g) p)) (offMarks p) := fun g =>
    S03S2A.simil_conf (ha0 g) (b g) fun z hz => by
      rw [S03S2A.points_offMarks] at hz ⊢
      exact fun h => hz ((S03S2A.simil_range (ha0 g) (b g) p z).1 h)
  have hoff : ∀ q δ, MeasurableSet {g | Metric.closedBall q δ ⊆ points (offMarks (backMarks (a g) (b g) p))} := fun q δ => by
    have e1 : {g | Metric.closedBall q δ ⊆ points (offMarks (backMarks (a g) (b g) p))} =
        ⋂ i, (fun g => backMarks (a g) (b g) p i) ⁻¹' (Metric.closedBall q δ)ᶜ := by
      ext g
      simp only [mem_ofPred_eq, S03S2A.points_offMarks, mem_iInter, mem_preimage, mem_compl_iff]
      exact ⟨fun h i hi => h hi ⟨i, rfl⟩, fun h w hw ⟨i, hi⟩ => h i (hi ▸ hw)⟩
    rw [e1]
    exact MeasurableSet.iInter fun i => hp' i Metric.isClosed_closedBall.measurableSet.compl
  have hsim : ∀ z, Measurable fun g => (points (offMarks (backMarks (a g) (b g) p))).indicator (simil (a g) (b g)) z := fun z => by
    have e1 : (fun g => (points (offMarks (backMarks (a g) (b g) p))).indicator (simil (a g) (b g)) z) =
        fun g => if ∀ i, backMarks (a g) (b g) p i ≠ z then a g * z + b g else 0 := by
      funext g
      have h1 : z ∈ points (offMarks (backMarks (a g) (b g) p)) ↔ ∀ i, backMarks (a g) (b g) p i ≠ z := by
        rw [S03S2A.points_offMarks]; simp
      by_cases h : ∀ i, backMarks (a g) (b g) p i ≠ z
      · rw [ite_eq_left h, indicator_of_mem (h1.2 h)]; rfl
      · rw [ite_eq_right h, indicator_of_notMem fun h' => h (h1.1 h')]
    rw [e1]
    refine Measurable.ite ?_ ((ha.mul_const z).add hb) measurable_const
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => hp' i (measurableSet_singleton z).compl
  have h1 := ae_all_iff.2 fun i => ae_of_ae_map (Lib.N2_3R.measurable_restrictField (U := ⊤) (V := offMarks p) le_top).aemeasurable
    (hread i (offMarks p) _ hμ.1 Γ _ ν inferInstance (fun g => simil (a g) (b g))
      (fun g => offMarks (backMarks (a g) (b g) p)) hc hoff hsim)
  filter_upwards [h1, van_ae hμ] with h hh hv
  filter_upwards [ae_all_iff.2 hh] with g hg
  have hct : Conf (simil (a g) (b g)) ⊤ ⊤ := S03S2A.simil_conf (ha0 g) (b g) fun _ _ => trivial
  set f := chg γ ⊤ (simil (a g) (b g)) h with hf
  set p' := backMarks (a g) (b g) p with hp'd
  have hrest : chg γ (offMarks p') (simil (a g) (b g)) (restrictField (offMarks p) h) = restrictField (offMarks p') f := by
    rw [chg_rest γ (hc g) le_top, hf, rest_chg γ hct le_top]
  have hmem : (p', f) ∈ G := fun i => cut_tendsto γ hv (ha0 g) (b g) (e i)
  have h2 : (fun i => if tsupport (e i) ⊆ points (offMarks p') then L i (qArea γ (restrictField (offMarks p') f)) else 0) =
      fun i => if tsupport (e i) ⊆ points (offMarks p') then f (e i) else 0 := funext fun i => by
    by_cases hi : tsupport (e i) ⊆ points (offMarks p')
    · have h3 := hg i hi
      rw [hrest, S03F1.restrict_eval le_top] at h3
      have h4 : asTest ⊤ (asTest (offMarks p') (e i)) = e i := by
        ext z; rw [S03F1.asTest_apply le_top, asTest_val _ hi]
      rw [ite_eq_left hi, ite_eq_left hi, h3, h4]
    · rw [ite_eq_right hi, ite_eq_right hi]
  show R (p', fun i => if tsupport (e i) ⊆ points (offMarks p') then L i (qArea γ (restrictField (offMarks p') f)) else 0) = f
  rw [h2]
  exact congrFun hRE ⟨(p', f), hmem⟩

end MoT.S03A10B
