import IGBlueprint.Lib.N28_4FinJoint
import IGBlueprint.Lib.N2_3Patch
import IGBlueprint.Lib.N2_3Obs

/-!
# Node 39.2: the field of a patch seen from a moving seed

`measurable_mv`: for a bounded window `O` the field `moveField O z c B.h`, on the set of the pairs `(z, B)` with
`closure O + z ⊆ B.dom`, is Borel in the pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N28_4Fin (maps_top)

/-- The seeds and patches for which the window `O` around the seed is well inside. -/
def Dom (O : Window) : Set (ℂ × Patch) := {x | ∀ w ∈ closure (points O), w + x.1 ∈ points x.2.dom}

theorem measurableSet_Dom {O : Window} (hO : IsCompact (closure (points O))) : MeasurableSet (Dom O) := by
  set K := closure (points O)
  have hKc : ∀ (δ : ℝ) (a : ℂ), IsCompact ((· + a) '' cthickening δ K) := fun δ a =>
    hO.cthickening.image (by fun_prop)
  have e : Dom O = ⋃ m : ℕ, ⋃ j : ℕ, ball (denseSeq ℂ j) (1 / ((m : ℝ) + 1)) ×ˢ
      {B : Patch | (· + denseSeq ℂ j) '' cthickening (1 / ((m : ℝ) + 1)) K ⊆ points B.dom} := by
    ext ⟨z, B⟩
    simp only [mem_iUnion, mem_prod, mem_ball]
    constructor
    · intro h
      have hc : IsCompact ((· + z) '' K) := hO.image (by fun_prop)
      obtain ⟨δ, hδ, hd⟩ := hc.exists_cthickening_subset_open B.dom.isOpen (by
        rintro _ ⟨w, hw, rfl⟩; exact h w hw)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
      have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨q, hq, j, rfl⟩ := Metric.dense_iff.1 (denseRange_denseSeq ℂ) z _ hm0
      refine ⟨m, j, by rw [dist_comm]; exact hq, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      rw [hO.cthickening_eq_biUnion_closedBall hm0.le] at hu
      obtain ⟨k, hk, hku⟩ := mem_iUnion₂.1 hu
      refine hd (mem_cthickening_of_dist_le _ (k + z) _ _ ⟨k, hk, rfl⟩ ?_)
      have h1 := dist_add_add_le u (denseSeq ℂ j) k z
      have h2 : dist u k ≤ _ := hku
      have h3 : dist (denseSeq ℂ j) z < _ := hq
      show dist (u + denseSeq ℂ j) (k + z) ≤ δ
      linarith
    · rintro ⟨m, j, h1, h2⟩ w hw
      have h3 := h2 ⟨w + z - denseSeq ℂ j, mem_cthickening_of_dist_le _ w _ _ hw ?_, rfl⟩
      · have e : w + z - denseSeq ℂ j + denseSeq ℂ j = w + z := by ring
        have h4 : w + z - denseSeq ℂ j + denseSeq ℂ j ∈ points B.dom := h3
        rwa [e] at h4
      · rw [dist_eq_norm, show w + z - denseSeq ℂ j - w = z - denseSeq ℂ j by ring, ← dist_eq_norm]
        exact h1.le
  rw [e]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun j => measurableSet_ball.prod ?_
  exact N2_3.measurable_patch_dom (N2_3.measurableSet_subset_window (hKc _ _))

variable {O U : Window}

/-- The field at the moved test. -/
def ev (O : Window) (φ : Test O) (x : ℂ × Patch) : ℝ :=
  if h : ∀ w ∈ points O, w + x.1 ∈ points x.2.dom then x.2.h (bk x.1 h φ) else 0

/-- **The value is continuous in the seed.** -/
theorem continuousAt_ev (hO : IsCompact (closure (points O))) (φ : Test O) {x₀ : ℂ} {B : Patch} (h₀ : (x₀, B) ∈ Dom O) :
    ContinuousAt (fun z => ev O φ (z, B)) x₀ := by
  have hc : IsCompact ((· + x₀) '' closure (points O)) := hO.image (by fun_prop)
  obtain ⟨δ, hδ, hd⟩ := hc.exists_cthickening_subset_open B.dom.isOpen (by
    rintro _ ⟨w, hw, rfl⟩; exact h₀ w hw)
  let S := closedBall x₀ δ
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : Compacts ℂ := ⟨cthickening δ ((· + x₀) '' closure (points O)), hc.cthickening⟩
  have hKm : ∀ x : S, ∀ w ∈ points O, w + (x : ℂ) ∈ (K : Set ℂ) := fun x w hw =>
    mem_cthickening_of_dist_le _ (w + x₀) _ _ ⟨w, subset_closure hw, rfl⟩ (by rw [dist_add_left]; exact x.2)
  have hm : ∀ x : S, ∀ w ∈ points O, w + (x : ℂ) ∈ points B.dom := fun x w hw => hd (hKm x w hw)
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => φ (y + -(x : ℂ)) :=
    fun x => φ.contDiff.comp (contDiff_id.add contDiff_const)
  have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), φ (y + -(x : ℂ)) = 0 := by
    intro x y hy
    by_contra hne
    have h1 : y + -(x : ℂ) ∈ points O := φ.tsupport_subset (subset_tsupport (φ : ℂ → ℝ) hne)
    have h2 := hKm x _ h1
    rw [neg_add_cancel_right] at h2
    exact hy h2
  have hD : ∀ i : ℕ, Continuous fun p : S × ℂ =>
      iteratedFDeriv ℝ i (fun y => φ (y + -(p.1 : ℂ))) p.2 := by
    intro i
    simp_rw [iteratedFDeriv_comp_add_right]
    exact (φ.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.add (continuous_subtype_val.comp continuous_fst).neg)
  have hcF := LQGMetric.continuous_testFamK K (fun (x : S) y => φ (y + -(x : ℂ))) hs hK hD
  have hKT : (K : Set ℂ) ⊆ (B.dom : Set ℂ) := hd
  have e : (fun x : S => bk (x : ℂ) (hm x) φ) =
      TestFunction.ofSupportedInCLM ℝ hKT ∘ LQGMetric.testFamK K _ hs hK := by
    funext x
    ext y
    show φ (y - x) = φ (y + -(x : ℂ))
    rw [sub_eq_add_neg]
  have h2 : Continuous fun x : S => bk (x : ℂ) (hm x) φ := by
    rw [e]; exact (TestFunction.ofSupportedInCLM ℝ hKT).continuous.comp hcF
  have h3 : Continuous fun x : S => ev O φ ((x : ℂ), B) := by
    have e2 : (fun x : S => ev O φ ((x : ℂ), B)) = fun x : S => B.h (bk (x : ℂ) (hm x) φ) :=
      funext fun x => dite_eq_left (hm x)
    rw [e2]; exact (map_continuous B.h).comp h2
  exact (continuousOn_iff_continuous_domRestrict.2 h3).continuousAt (closedBall_mem_nhds _ hδ)

theorem measurable_ev_right (φ : Test O) (z : ℂ) (hO : IsCompact (closure (points O))) :
    Measurable fun B : Patch => (Dom O).indicator (ev O φ) (z, B) := by
  let ψ : PlaneTest := bk z (fun _ _ => trivial) φ
  have hm : MeasurableSet {B : Patch | (z, B) ∈ Dom O} := measurable_prodMk_left (measurableSet_Dom hO)
  have e : (fun B : Patch => (Dom O).indicator (ev O φ) (z, B)) =
      {B : Patch | (z, B) ∈ Dom O}.indicator fun B => B.read ψ := by
    funext B
    by_cases h : (z, B) ∈ Dom O
    · rw [indicator_of_mem h, indicator_of_mem (show B ∈ {B : Patch | (z, B) ∈ Dom O} from h)]
      have h1 : ∀ w ∈ points O, w + z ∈ points B.dom := fun w hw => h w (subset_closure hw)
      have h2 : tsupport (ψ : ℂ → ℝ) ⊆ points B.dom := (bk z h1 φ).tsupport_subset
      show ev O φ (z, B) = _
      unfold ev Patch.read
      rw [dite_eq_left h1, ite_eq_left h2]
      congr 1
      exact (N2_3.asTest_self (bk z h1 φ)).symm
    · rw [indicator_of_notMem h, indicator_of_notMem (show B ∉ {B : Patch | (z, B) ∈ Dom O} from h)]
  rw [e]
  exact (N2_3.measurable_patch_read ψ).indicator hm

theorem measurable_ev (hO : IsCompact (closure (points O))) (φ : Test O) :
    Measurable ((Dom O).indicator (ev O φ)) := by
  let s : ℕ → SimpleFunc (ℂ × Patch) ℂ := fun n =>
    (SimpleFunc.approxOn (id : ℂ → ℂ) measurable_id univ 0 trivial n).comp Prod.fst measurable_fst
  have hs : ∀ x : ℂ × Patch, Tendsto (fun n => s n x) atTop (𝓝 x.1) := fun x =>
    SimpleFunc.tendsto_approxOn (s := univ) (y₀ := (0 : ℂ)) measurable_id (mem_univ _) (by simp)
  have h1 : ∀ n, Measurable fun x : ℂ × Patch => (Dom O).indicator (ev O φ) (s n x, x.2) := fun n =>
    SimpleFunc.measurable_bind (s n) (fun z x => (Dom O).indicator (ev O φ) (z, x.2)) fun z =>
      (measurable_ev_right φ z hO).comp measurable_snd
  refine measurable_of_tendsto_metrizable (fun n => (h1 n).indicator (measurableSet_Dom hO)) (tendsto_pi_nhds.2 fun x => ?_)
  by_cases hx : x ∈ Dom O
  · simp only [indicator_of_mem hx]
    have h2 := (continuousAt_ev hO φ (x₀ := x.1) (B := x.2) hx).tendsto.comp (hs x)
    refine h2.congr' ?_
    have h3 : ∀ᶠ z in 𝓝 x.1, (z, x.2) ∈ Dom O := by
      have hc : IsCompact ((· + x.1) '' closure (points O)) := hO.image (by fun_prop)
      obtain ⟨δ, hδ, hd⟩ := hc.exists_cthickening_subset_open x.2.dom.isOpen (by
        rintro _ ⟨w, hw, rfl⟩; exact hx w hw)
      filter_upwards [closedBall_mem_nhds x.1 hδ] with z hz w hw
      exact hd (mem_cthickening_of_dist_le _ (w + x.1) _ _ ⟨w, hw, rfl⟩ (by rw [dist_add_left]; exact hz))
    filter_upwards [(hs x).eventually h3] with n hn
    exact (indicator_of_mem hn _).symm
  · simp only [indicator_of_notMem hx]
    exact tendsto_const_nhds

/-- The moved field of a patch. -/
def mv (O : Window) (c : ℝ) (x : ℂ × Patch) : Fld O := if x ∈ Dom O then moveField O x.1 c x.2.h else 0

/-- **The moved field is Borel in the seed and the patch.** -/
theorem measurable_mv (hO : IsCompact (closure (points O))) (c : ℝ) : Measurable (mv O c) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e : (fun x : ℂ × Patch => mv O c x φ) = fun x => (Dom O).indicator (ev O φ) x +
      (Dom O).indicator (fun _ => c * mass φ) x := by
    funext x
    unfold mv
    by_cases hx : x ∈ Dom O
    · have h1 : ∀ w ∈ points O, w + x.1 ∈ points x.2.dom := fun w hw => hx w (subset_closure hw)
      rw [ite_eq_left hx, indicator_of_mem hx, indicator_of_mem hx, moveField_apply h1]
      unfold ev
      rw [dite_eq_left h1]
    · rw [ite_eq_right hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero]; rfl
  rw [e]
  exact (measurable_ev hO φ).add (measurable_const.indicator (measurableSet_Dom hO))

end IGBlueprint.Lib.N39_2Fin
