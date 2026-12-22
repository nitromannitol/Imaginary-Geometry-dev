import IGBlueprint.Lib.N29_5Diamond
import IGBlueprint.Lib.N34_4ReachMeas

/-! Node 34.4, `above_measurable`: the point of the chart of a lens which lies over the mark
is a Borel function of the closed chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N29_5

/-- A valid chart maps the half plane onto the room. -/
private lemma chart_onto {l : Lens} (hl : l.valid) {u : ℂ} (hu : u ∈ points l.dom) :
    ∃ w ∈ H, l.chart (pt w) = packed u := by
  obtain ⟨hunif, hmaps, -, -, -⟩ := hl
  obtain ⟨z, ⟨w, hw, rfl⟩, h⟩ :=
    hunif.2.2.1.surjOn (show pt u ∈ onSphere l.dom from mem_image_of_mem _ hu)
  refine ⟨w, hw, ?_⟩
  obtain ⟨w', _, h'⟩ := hmaps (mem_image_of_mem pt hw)
  have h2 : unpack (l.chart (pt w)) = u := OnePoint.coe_injective h
  rw [← h', unpack_packed] at h2
  rw [← h', h2]

/-- **Borel preimage of the mark.** One Borel function of the closed chart gives, for every
valid lens with injective projection which contains `m`, a point of the half plane over `m`. -/
theorem exists_mark_preimage (m : ℂ) (hm : m ≠ 0) :
    ∃ ζ : SphereMap → ℂ, Measurable ζ ∧ ∀ l : Lens, l.valid → InjOn l.project H →
      m ∈ l.physical → ∀ F : SphereMap, EqOn F l.chart (closure half) →
        ζ F ∈ H ∧ l.project (ζ F) = m := by
  let y : ℤ → ℂ := fun n => Complex.log m + n * (2*π*Complex.I)
  let q : ℤ → ℂ := fun n =>
    squeeze (y n).re + ((1-|squeeze (y n).re|)*squeeze (y n).im : ℝ)*Complex.I
  have hq : ∀ n, packed (y n) = pt (q n) := fun n => rfl
  have hexp : ∀ n, Complex.exp (y n) = m := fun n => by
    change Complex.exp (Complex.log m + n * (2*π*Complex.I)) = m
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hm]
  let K : ℕ → Set ℂ := fun N => Metric.closedBall 0 N ∩ {z | 1/((N:ℝ)+1) ≤ z.im}
  have hK : ∀ N, IsCompact (K N) := fun N =>
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKH : ∀ N, K N ⊆ H := fun N z hz => by
    have h1 : (0:ℝ) < 1/((N:ℝ)+1) := by positivity
    exact lt_of_lt_of_le h1 hz.2
  have hHK : ∀ w ∈ H, ∃ N, w ∈ K N := fun w hw => by
    have hw' : 0 < w.im := hw
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hw'
    obtain ⟨k, hk⟩ := exists_nat_ge ‖w‖
    refine ⟨max n k, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact hk.trans (by exact_mod_cast le_max_right n k)
    · refine le_trans ?_ hn.le
      exact one_div_le_one_div_of_le (by positivity) (by
        have h : (n : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_left n k
        linarith)
  have : BorelSpace Sph := ⟨rfl⟩
  -- the zero test on a compact part of the half plane
  have test : ∀ (C : Set ℂ), IsCompact C → ∀ n : ℤ, ∃ T : Set SphereMap, MeasurableSet T ∧
      ∀ F : SphereMap, ContinuousOn (fun z => F (pt z)) C →
        (F ∈ T ↔ ∃ w ∈ C, F (pt w) = pt (q n)) := by
    intro C hC n
    obtain ⟨D, hDC, hDc, hDd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace C
      ).exists_countable_dense_subset
    let U : ℕ → Set Sph := fun j => pt '' Metric.ball (q n) (1/((j:ℝ)+1))
    have hU : ∀ j, IsOpen (U j) := fun j => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    refine ⟨⋂ j : ℕ, ⋃ d ∈ D, {F | F (pt d) ∈ U j}, MeasurableSet.iInter fun j =>
      MeasurableSet.biUnion hDc fun d _ =>
        (hU j).measurableSet.preimage (measurable_pi_apply (pt d)), fun F hF => ?_⟩
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq, exists_prop]
    constructor
    · intro h
      choose d hd hdU using h
      obtain ⟨w, hw, φ, hφ, hlim⟩ := hC.tendsto_subseq fun j => hDC (hd j)
      refine ⟨w, hw, ?_⟩
      have h1 : Tendsto (fun j => F (pt (d (φ j)))) atTop (𝓝 (F (pt w))) :=
        (hF w hw).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hlim, Eventually.of_forall fun j => hDC (hd (φ j))⟩)
      choose u hu hue using fun j => hdU j
      have h2 : Tendsto u atTop (𝓝 (q n)) := by
        refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
          (fun j => (mem_ball.1 (hu j)).le) tendsto_one_div_add_atTop_nhds_zero_nat)
      have h3 : Tendsto (fun j => F (pt (d (φ j)))) atTop (𝓝 (pt (q n))) := by
        have h4 := (OnePoint.continuous_coe.tendsto (q n)).comp (h2.comp hφ.tendsto_atTop)
        exact h4.congr fun j => hue (φ j)
      exact tendsto_nhds_unique h1 h3
    · rintro ⟨w, hw, he⟩ j
      have h1 : F (pt w) ∈ U j := by
        rw [he]
        exact mem_image_of_mem _ (mem_ball_self (by positivity))
      have h2 := (hF w hw) ((hU j).mem_nhds h1)
      obtain ⟨V, hV, hwV, hVs⟩ := mem_nhdsWithin.1 h2
      obtain ⟨d, hdV, hd⟩ := mem_closure_iff.1 (hDd hw) V hV hwV
      exact ⟨d, hd, hVs ⟨hdV, hDC hd⟩⟩
  -- one coordinate of the solution
  have coord : ∀ e : ℂ → ℝ, Continuous e → ∃ a : SphereMap → ℝ, Measurable a ∧
      ∀ F : SphereMap, ContinuousOn (fun z => F (pt z)) H → ∀ z0 ∈ H,
        (∀ w ∈ H, (∃ n, F (pt w) = pt (q n)) ↔ w = z0) → a F = e z0 := by
    intro e he
    have hC : ∀ (r : ℚ) (N : ℕ), IsCompact (K N ∩ {z | e z ≤ r}) := fun r N =>
      (hK N).inter_right (isClosed_le he continuous_const)
    choose T hTm hT using fun (r : ℚ) (N : ℕ) (n : ℤ) => test _ (hC r N) n
    let A : ℚ → Set SphereMap := fun r => ⋃ N, ⋃ n, T r N n
    have hA : ∀ r, MeasurableSet (A r) := fun r =>
      MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun n => hTm r N n
    let t : ℚ → SphereMap → EReal := fun r F => if F ∈ A r then ((r : ℝ) : EReal) else ⊤
    have ht : ∀ r, Measurable (t r) := fun r =>
      Measurable.ite (hA r) measurable_const measurable_const
    refine ⟨fun F => (⨅ r, t r F).toReal, measurable_ereal_toReal.comp (Measurable.iInf ht),
      fun F hF z0 hz0 huniq => ?_⟩
    have key : ∀ r : ℚ, F ∈ A r ↔ e z0 ≤ r := by
      intro r
      have hFC : ∀ N, ContinuousOn (fun z => F (pt z)) (K N ∩ {z | e z ≤ r}) := fun N =>
        hF.mono (inter_subset_left.trans (hKH N))
      simp only [A, mem_iUnion]
      constructor
      · rintro ⟨N, n, h⟩
        obtain ⟨w, ⟨hwK, hwe⟩, hFw⟩ := (hT r N n F (hFC N)).1 h
        rwa [(huniq w (hKH N hwK)).1 ⟨n, hFw⟩] at hwe
      · intro h
        obtain ⟨N, hN⟩ := hHK z0 hz0
        obtain ⟨n, hn⟩ := (huniq z0 hz0).2 rfl
        exact ⟨N, n, (hT r N n F (hFC N)).2 ⟨z0, ⟨hN, h⟩, hn⟩⟩
    have hinf : (⨅ r, t r F) = ((e z0 : ℝ) : EReal) := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => ?_) (le_iInf fun r => ?_)
      · obtain ⟨r, hr1, hr2⟩ := EReal.exists_rat_btwn_of_lt hb
        have h1 : e z0 ≤ r := (EReal.coe_lt_coe_iff.1 hr1).le
        refine (iInf_le _ r).trans (le_of_eq_of_le (if_pos ((key r).2 h1)) hr2.le)
      · by_cases h : F ∈ A r
        · exact (EReal.coe_le_coe_iff.2 ((key r).1 h)).trans (le_of_eq (if_pos h).symm)
        · exact le_top.trans (le_of_eq (if_neg h).symm)
    change (⨅ r, t r F).toReal = e z0
    rw [hinf, EReal.toReal_coe]
  obtain ⟨a, ha, hae⟩ := coord Complex.re Complex.continuous_re
  obtain ⟨b, hb, hbe⟩ := coord Complex.im Complex.continuous_im
  refine ⟨fun F => (a F : ℂ) + (b F : ℂ) * Complex.I,
    (Complex.measurable_ofReal.comp ha).add
      ((Complex.measurable_ofReal.comp hb).mul_const _), fun l hl hinj hml F hF => ?_⟩
  have hmem : ∀ d ∈ H, pt d ∈ closure half := fun d hd =>
    subset_closure (mem_image_of_mem pt hd)
  have hG : ContinuousOn (fun z => F (pt z)) H :=
    (hl.2.2.1.comp OnePoint.continuous_coe.continuousOn hmem).congr fun z hz => hF (hmem z hz)
  have hsol : ∀ w ∈ H, (∃ n, F (pt w) = pt (q n)) ↔ l.project w = m := by
    intro w hw
    obtain ⟨u, _, hu⟩ := hl.2.1 (mem_image_of_mem pt hw)
    have hp : l.project w = Complex.exp u := by
      change Complex.exp (unpack (l.chart (pt w))) = _
      rw [← hu, unpack_packed]
    rw [hp, hF (hmem w hw), ← hu]
    constructor
    · rintro ⟨n, hn⟩
      rw [← hq] at hn
      have := congrArg unpack hn
      rw [unpack_packed, unpack_packed] at this
      rw [this, hexp]
    · intro h
      have : Complex.exp u = Complex.exp (Complex.log m) := by rw [h, Complex.exp_log hm]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
      exact ⟨n, by rw [← hq]; exact congrArg packed hn⟩
  obtain ⟨u, hu, hum⟩ := hml
  obtain ⟨z0, hz0, hch⟩ := chart_onto hl hu
  have hz0m : l.project z0 = m := by
    change Complex.exp (unpack (l.chart (pt z0))) = m
    rw [hch, unpack_packed, hum]
  have huniq : ∀ w ∈ H, (∃ n, F (pt w) = pt (q n)) ↔ w = z0 := fun w hw => by
    rw [hsol w hw]
    exact ⟨fun h => hinj hw hz0 (h.trans hz0m.symm), fun h => h ▸ hz0m⟩
  have e : (a F : ℂ) + (b F : ℂ) * Complex.I = z0 := by
    rw [hae F hG z0 hz0 huniq, hbe F hG z0 hz0 huniq, Complex.re_add_im]
  change (a F : ℂ) + (b F : ℂ) * Complex.I ∈ H ∧
    l.project ((a F : ℂ) + (b F : ℂ) * Complex.I) = m
  rw [e]
  exact ⟨hz0, hz0m⟩

end IGBlueprint.Lib.N34_4
