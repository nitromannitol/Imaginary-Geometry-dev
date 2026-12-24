import IGBlueprint.Lib.N78_MucRef
import IGBlueprint.Lib.N80_5FinJnExc8
import IGBlueprint.Lib.N79_1FedBevSep

/-!
# Node 78.1: the component at a point is an event; the edge which it reaches

`comp_meas`: "`v` lies in the component at `w` of `{g > 0}`" is an event. `reach_iff`: a component of the strip off `K` reaches the edge off `K` when it does
so along a horizontal segment at a rational height.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le)
open IGBlueprint.Root80_5.CW (Code measurableSet_component)

namespace IGBlueprint.Lib.N78_Muc

variable {Y : Type*} [MeasurableSpace Y]

theorem code_of {g : Y → ℂ → ℝ} (hc : ∀ y, Continuous (g y)) (hm : ∀ z, Measurable fun y => g y z) : Code fun y => {z | g y z ≤ 0} where
  closed y := isClosed_le (hc y) continuous_const
  mem := by
    have h1 : Measurable fun x : ℂ × Y => g x.2 x.1 := measurable_uncurry_of_continuous_of_measurable (u := fun z y => g y z) hc hm
    exact measurableSet_le (h1.comp measurable_swap) measurable_const
  miss K hK := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have e : {y | Disjoint K {z | g y z ≤ 0}} = {y | ∀ z : K, 0 < g y z} := by
      ext y
      simp only [mem_ofPred_eq, disjoint_left, not_le, Subtype.forall]
    rw [e]
    exact all_pos (fun y => (hc y).comp continuous_subtype_val) fun z => hm z

theorem comp_meas {g : Y → ℂ → ℝ} (hc : ∀ y, Continuous (g y)) (hm : ∀ z, Measurable fun y => g y z) {w v : Y → ℂ} (hw : Measurable w) (hv : Measurable v) :
    MeasurableSet {y | v y ∈ connectedComponentIn {z | 0 < g y z} (w y)} := by
  have h1 : Measurable fun x : ℂ × Y => g x.2 x.1 := measurable_uncurry_of_continuous_of_measurable (u := fun z y => g y z) hc hm
  have hC := code_of (g := fun y z => g y (z + w y)) (fun y => (hc y).comp (by fun_prop)) fun z => h1.comp ((measurable_const.add hw).prodMk measurable_id)
  have h2 := (measurable_id.prodMk (hv.sub hw)) (measurableSet_component hC 0)
  convert h2 using 1
  ext y
  have e : {z : ℂ | g y (z + w y) ≤ 0}ᶜ = {z | 0 < g y (z + w y)} := by ext z; simp
  show _ ↔ v y - w y ∈ connectedComponentIn {z : ℂ | g y (z + w y) ≤ 0}ᶜ 0
  rw [e]
  by_cases h0 : w y ∈ {z | 0 < g y z}
  · have h3 := (Homeomorph.addRight (w y)).image_connectedComponentIn (s := {z | 0 < g y (z + w y)}) (x := 0) (show 0 < g y (0 + w y) by rw [zero_add]; exact h0)
    have h4 : (Homeomorph.addRight (w y)) '' {z | 0 < g y (z + w y)} = {z | 0 < g y z} := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hz; exact ⟨z - w y, by simpa using hz, by simp⟩
    rw [h4] at h3
    have h5 : (Homeomorph.addRight (w y)) 0 = w y := by simp
    rw [h5] at h3
    show v y ∈ connectedComponentIn {z | 0 < g y z} (w y) ↔ _
    rw [← h3]
    constructor
    · rintro ⟨u, hu, e'⟩
      have : u = v y - w y := by rw [← e']; simp
      rwa [← this]
    · intro h; exact ⟨_, h, by simp⟩
  · show v y ∈ connectedComponentIn {z | 0 < g y z} (w y) ↔ _
    rw [connectedComponentIn_eq_empty h0, connectedComponentIn_eq_empty (by simpa using h0)]
    simp

/-- The point at the distance `s` from the edge, at the height `y`. -/
def ept (M s y : ℝ) : ℂ := ((M - s : ℝ) : ℂ) + y * Complex.I

theorem ept_re (M s y : ℝ) : (ept M s y).re = M - s := by simp [ept]
theorem ept_im (M s y : ℝ) : (ept M s y).im = y := by simp [ept]
theorem ept_zero (M y : ℝ) : ept M 0 y = (M : ℂ) + y * Complex.I := by simp [ept]

theorem ept_cont (M y : ℝ) : Continuous fun s => ept M s y := by unfold ept; fun_prop

/-- **Reaching the edge.** -/
theorem reach_iff {M : ℝ} (hM : 0 < M) {K : Set ℂ} (hK : IsClosed K) (w₀ : ℂ) :
    (∃ y : ℝ, (M : ℂ) + y * Complex.I ∉ K ∧ (M : ℂ) + y * Complex.I ∈ closure (connectedComponentIn (vst M \ K) w₀)) ↔
      ∃ y δ : ℚ, 0 < δ ∧ (∀ s : unitInterval, ept M (s * δ) y ∉ K) ∧ ept M δ y ∈ connectedComponentIn (vst M \ K) w₀ := by
  constructor
  · rintro ⟨y, h1, h2⟩
    obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ h1
    set r := min r₀ M with hr
    have hr0 : 0 < r := lt_min hr₀ hM
    have hdis : Disjoint (ball ((M : ℂ) + y * Complex.I) r) K :=
      disjoint_left.2 fun w hw hw' => hr₀' (ball_subset_ball (min_le_left _ _) hw) hw'
    obtain ⟨v, hv, hv'⟩ := Metric.mem_closure_iff.1 h2 r hr0
    have hhd := half_disc (p := (M : ℂ) + y * Complex.I) (by simp) (min_le_right _ _) hdis (mem_ball_comm.1 (mem_ball.2 hv'))
      (connectedComponentIn_subset _ _ hv).1.2 hv
    obtain ⟨δ, hδ, hδ'⟩ := exists_rat_btwn (show (0 : ℝ) < r / 2 by linarith)
    obtain ⟨y', hy, hy'⟩ := exists_rat_btwn (show y < y + r / 2 by linarith)
    have hb : ∀ s : ℝ, 0 ≤ s → s ≤ δ → ept M s y' ∈ ball ((M : ℂ) + y * Complex.I) r := fun s hs hs' => by
      rw [mem_ball, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 : (ept M s y' - ((M : ℂ) + y * Complex.I)).re = -s := by simp [ept]
      have e2 : (ept M s y' - ((M : ℂ) + y * Complex.I)).im = y' - y := by simp [ept]
      rw [e1, e2, abs_neg, abs_of_nonneg hs, abs_of_pos (by linarith)]
      linarith
    refine ⟨y', δ, by exact_mod_cast hδ, fun s h => disjoint_left.1 hdis (hb _ (mul_nonneg s.2.1 hδ.le) (mul_le_of_le_one_left hδ.le s.2.2)) h,
      hhd ⟨hb δ hδ.le le_rfl, ?_⟩⟩
    show (ept M δ y').re < M
    rw [ept_re]; linarith
  · rintro ⟨y, δ, hδ, h1, h2⟩
    have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
    have hδM : (0 : ℝ) < M - δ := by
      have := (connectedComponentIn_subset _ _ h2).1.1
      rwa [ept_re] at this
    refine ⟨y, by simpa [ept_zero] using h1 0, ?_⟩
    have hs : (fun s => ept M s y) '' Ioc 0 (δ : ℝ) ⊆ vst M \ K := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨⟨by rw [ept_re]; linarith [hs.2], by rw [ept_re]; linarith [hs.1]⟩, ?_⟩
      have := h1 ⟨s / δ, div_nonneg hs.1.le hδ'.le, (div_le_one hδ').2 hs.2⟩
      simpa [div_mul_cancel₀ _ hδ'.ne'] using this
    have hp : IsPreconnected ((fun s => ept M s y) '' Ioc 0 (δ : ℝ)) := isPreconnected_Ioc.image _ (ept_cont M y).continuousOn
    have h3 := hp.subset_connectedComponentIn ⟨δ, ⟨hδ', le_rfl⟩, rfl⟩ hs
    rw [connectedComponentIn_eq h2]
    refine closure_mono h3 ?_
    rw [← ept_zero]
    refine image_closure_subset_closure_image (ept_cont M y) ⟨0, ?_, rfl⟩
    rw [closure_Ioc hδ'.ne]; exact ⟨le_rfl, hδ'.le⟩

end IGBlueprint.Lib.N78_Muc
