import IGBlueprint.Lib.N27_1_RecordShore
import IGBlueprint.Lib.N27_1_CutProper
import IGBlueprint.Lib.N21_3Sph
import IGBlueprint.Lib.N74_1Norm

/-! Node 27.1, piece 8.07: finite patches on which the seen shore is a bank chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open IGBlueprint.Lib.N74_1Ray
open N22_1 InteractingSLE.GFF
open N25_2

namespace Items

/-- Circle points of an exterior chart lie on its compact hull. -/
theorem circle_mem_hull {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f)
    (hK : (0 : ℂ) ∈ K) (hKc : IsCompact K) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : f (pt ζ) ∈ pt '' K := by
  by_contra hy
  have hcl : MapsTo pt (closedBall 0 1) (closure disc) := by
    intro z hz
    have : z ∈ closure D := by
      show z ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]; exact hz
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, this, rfl⟩
  have hζc : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  have hmem : f (pt ζ) ∈ closure (unboundedComp K) := by
    have h1 : f (pt ζ) ∈ closure (f '' disc) :=
      ((hf.1.2 _ (hcl hζc)).mono subset_closure).mem_closure_image (hcl hζc)
    exact closure_mono (hf.1.1.2.2.1.mapsTo.image_subset) h1
  have hyU : f (pt ζ) ∈ unboundedComp K := by
    have hpole : pole ∈ unboundedComp K := N74_1Norm.pole_mem
    have hsub : unboundedComp K ⊆ (pt '' K)ᶜ := connectedComponentIn_subset _ _
    induction hw : f (pt ζ) using OnePoint.rec with
    | infty => exact hpole
    | coe w =>
      rw [hw] at hy hmem
      have hwK : w ∈ Kᶜ := fun h => hy ⟨w, h, rfl⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl w hwK
      have hopen : IsOpen (pt '' ball w ε) := OnePoint.isOpen_image_coe.2 isOpen_ball
      have hBF : pt '' ball w ε ⊆ (pt '' K)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
        have hzz : z' = z := OnePoint.coe_injective he
        exact hball hz (hzz ▸ hz')
      obtain ⟨p, hpB, hpU⟩ := mem_closure_iff.1 hmem _ hopen ⟨w, mem_ball_self hε, rfl⟩
      have hBc : IsPreconnected (pt '' ball w ε) :=
        (convex_ball w ε).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
      have h2 : pt '' ball w ε ⊆ connectedComponentIn (pt '' K)ᶜ p :=
        hBc.subset_connectedComponentIn hpB hBF
      have h3 : connectedComponentIn (pt '' K)ᶜ p = unboundedComp K :=
        (connectedComponentIn_eq hpU).symm
      exact h3 ▸ h2 ⟨w, mem_ball_self hε, rfl⟩
  have hy0 : f (pt ζ) ≠ pt 0 := fun h => hy ⟨0, hK, h.symm⟩
  obtain ⟨_, ⟨z₀, hz₀, rfl⟩, hz₀e⟩ := hf.1.1.2.2.1.surjOn hyU
  have hD : IsOpen D := isOpen_ball
  have hd := N74_1Norm.differentiableOn_recip' hf.1 hK
  have hi := N74_1Norm.injOn_recip' hf.1 hK
  have hn₀ : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  set r : ℝ := (1 - ‖z₀‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hWD : ball z₀ r ⊆ D := fun z hz => by
    rw [mem_ball] at hz
    show z ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z z₀
    rw [← dist_eq_norm] at this
    linarith
  have hO : IsOpen (recip f '' ball z₀ r) :=
    QuantumZipper.CA.isOpen_image_of_injOn hD hd hi isOpen_ball hWD
  have hw : recip f ζ ∈ recip f '' ball z₀ r :=
    ⟨z₀, mem_ball_self hr0, by rw [recip_apply, recip_apply, hz₀e]⟩
  have hc : ContinuousWithinAt (recip f) (closedBall 0 1) ζ := by
    have h1 : ContinuousWithinAt (f ∘ pt) (closedBall 0 1) ζ :=
      (hf.1.2 _ (hcl hζc)).comp OnePoint.continuous_coe.continuousWithinAt hcl
    have h2 := ContinuousAt.comp_continuousWithinAt (g := fun y : Sph => (value y)⁻¹)
      (f := f ∘ pt) (N74_1Kernel.continuousAt_invValue hy0) h1
    refine h2.congr (fun z _ => recip_apply f z) (recip_apply f ζ)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 hc _
    (Metric.isOpen_iff.1 hO _ hw).choose_spec.1
  have hεO := (Metric.isOpen_iff.1 hO _ hw).choose_spec.2
  set t : ℝ := min (min δ r) 1 / 2 with ht
  have ht0 : 0 < t := by rw [ht]; exact half_pos (lt_min (lt_min hδ hr0) one_pos)
  have htδ : t < δ := by
    rw [ht]; linarith [min_le_left (min δ r) 1, min_le_left δ r]
  have htr : t < r := by
    rw [ht]; linarith [min_le_left (min δ r) 1, min_le_right δ r]
  have ht1 : t < 1 := by rw [ht]; linarith [min_le_right (min δ r) 1]
  set z : ℂ := ((1 - t : ℝ) : ℂ) * ζ with hz
  have hnz : ‖z‖ = 1 - t := by
    rw [hz, norm_mul, Complex.norm_real, hζ, mul_one, Real.norm_of_nonneg (by linarith)]
  have hdz : dist z ζ = t := by
    rw [dist_eq_norm, hz]
    have : ((1 - t : ℝ) : ℂ) * ζ - ζ = -((t : ℂ) * ζ) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, hζ, mul_one, Real.norm_of_nonneg ht0.le]
  have hzD : z ∈ D := mem_ball_zero_iff.2 (by rw [hnz]; linarith)
  have hzO : recip f z ∈ recip f '' ball z₀ r :=
    hεO (hδc (mem_closedBall_zero_iff.2 (by rw [hnz]; linarith)) (by rw [hdz]; exact htδ))
  obtain ⟨z', hz', hzz'⟩ := hzO
  have := hi (hWD hz') hzD hzz'
  rw [this, mem_ball] at hz'
  have h1 := norm_le_norm_add_norm_sub' z z₀
  rw [← dist_eq_norm] at h1
  have h2 : ‖z₀‖ = 1 - 2 * r := by rw [hr]; ring
  linarith

/-- A shore whose dense test points stay in a closed part of the window is a bank chart of the
remaining window. -/
theorem bankChart_shore {U : Window} {b : PlaneRay} {T : ℝ} (h : ExitReg U b T) (c : ℚ)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) {S : Set ℂ} (hS : IsClosed S) (hSU : S ⊆ points U)
    (hQ : ∀ i, TopologicalSpace.denseSeq ℂ i ∈ halfDisk r →
      shore b T c (TopologicalSpace.denseSeq ℂ i) ∈ S) :
    bankChart (points U \ b.trace T) r (shore b T c) := by
  have hKc : IsCompact (b.trace T) := h.2.1
  have hK0 : (0 : ℂ) ∈ b.trace T := mem_insert _ _
  have hrec : reciprocalDisk (b.trace T) T (b.inv T) := (h.1.1.2.2.2 T le_rfl).2.1.1
  set E : ℂ → ℂ := fun v => Complex.exp (Complex.I * ((c:ℂ) + v)) with hE
  have hEc : Continuous E := by rw [hE]; fun_prop
  have hEd : Differentiable ℂ E := by rw [hE]; fun_prop
  have hopen : IsOpen (halfDisk r) := by
    refine IsOpen.inter ?_ isOpen_ball
    exact isOpen_lt continuous_const Complex.continuous_im
  have hEn : ∀ v : ℂ, ‖E v‖ = Real.exp (-v.im) := by
    intro v
    rw [hE]
    simp [Complex.norm_exp]
  have hEp : MapsTo E (halfDisk r) (N21_3.puncDisc : Set ℂ) := by
    intro v hv
    have him : 0 < v.im := hv.1
    refine ⟨?_, ?_⟩
    · show E v ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, hEn]
      exact Real.exp_lt_one_iff.2 (by linarith)
    · exact Complex.exp_ne_zero _
  have hcb := N21_3.isConformalBijection_chart hrec
  have hfe : EqOn (shore b T c) (N21_3.chart (b.inv T) ∘ E) (halfDisk r) := by
    intro v hv
    exact if_pos hv.1
  have hspec : ∀ v ∈ halfDisk r, b.inv T (pt (E v)) = pt (shore b T c v) := by
    intro v hv
    rw [hfe hv]
    exact N21_3.chart_spec hrec (hEp hv)
  have hdiff : DifferentiableOn ℂ (shore b T c) (halfDisk r) :=
    (hcb.1.comp hEd.differentiableOn hEp).congr hfe
  have havoid : ∀ v ∈ halfDisk r, shore b T c v ∉ b.trace T := by
    intro v hv hK
    have h1 : b.inv T (pt (E v)) ∈ unboundedComp (b.trace T) :=
      hrec.1.1.2.2.1.mapsTo ⟨E v, (hEp hv).1, rfl⟩
    have h2 := connectedComponentIn_subset (pt '' b.trace T)ᶜ pole h1
    rw [hspec v hv] at h2
    exact h2 ⟨_, hK, rfl⟩
  refine ⟨hr, hdiff, ?_, ?_, ?_⟩
  · intro v hv w hw hvw
    have h1 : E v = E w := by
      refine hcb.2.injOn (hEp hv) (hEp hw) ?_
      have h2 := hfe hv
      have h3 := hfe hw
      simp only [Function.comp_apply] at h2 h3
      rw [← h2, ← h3, hvw]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h4 : v - w = (n:ℂ) * (2 * π) := by
      have h5 : Complex.I * (v - w) = Complex.I * ((n:ℂ) * (2 * π)) := by
        linear_combination hn
      exact mul_left_cancel₀ Complex.I_ne_zero h5
    have h6 : ‖v - w‖ < 2 := by
      have hv' := mem_ball_zero_iff.1 hv.2
      have hw' := mem_ball_zero_iff.1 hw.2
      calc ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
        _ < 2 := by linarith
    have h7 : n = 0 := by
      by_contra hn0
      have h8 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h9 : ‖v - w‖ = |(n:ℝ)| * (2 * π) := by
        rw [h4, norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have h10 : 2 * π ≤ ‖v - w‖ := by
        rw [h9]
        exact le_mul_of_one_le_left (by positivity) h8
      linarith [Real.pi_gt_three]
    rw [h7] at h4
    simp only [Int.cast_zero, zero_mul] at h4
    exact sub_eq_zero.1 h4
  · intro v hv
    refine ⟨hSU ?_, havoid v hv⟩
    have hd := (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter hopen
    have h1 : shore b T c v ∈
        closure (shore b T c '' (halfDisk r ∩ range (TopologicalSpace.denseSeq ℂ))) :=
      ((hdiff.continuousOn v hv).mono inter_subset_left).mem_closure_image (hd hv)
    refine closure_minimal ?_ hS h1
    rintro _ ⟨w, ⟨hw, i, rfl⟩, rfl⟩
    exact hQ i hw
  · intro x hx L hL hLc
    have hζ : ‖E x‖ = 1 := by
      rw [hEn]
      simp
    have hy := circle_mem_hull hrec hK0 hKc hζ
    have hcl : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → pt z ∈ closure disc := by
      intro z hz
      have : z ∈ closure D := by
        show z ∈ closure (ball (0 : ℂ) 1)
        rw [closure_ball _ one_ne_zero]; exact hz
      exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, this, rfl⟩
    have hmaps : MapsTo (fun w => pt (E w)) (halfDisk r) (closure disc) := by
      intro w hw
      exact hcl _ (ball_subset_closedBall (hEp hw).1)
    have hcont : Tendsto (fun w => b.inv T (pt (E w))) (𝓝[halfDisk r] (x:ℂ))
        (𝓝 (b.inv T (pt (E x)))) := by
      have h1 : ContinuousWithinAt (b.inv T) (closure disc) (pt (E x)) :=
        hrec.1.2 _ (hcl _ (mem_closedBall_zero_iff.2 hζ.le))
      exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨((OnePoint.continuous_coe.comp hEc).tendsto (x:ℂ)).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun w hw => hmaps hw⟩)
    have hLs : IsClosed (pt '' L) := (hLc.image OnePoint.continuous_coe).isClosed
    have hyL : b.inv T (pt (E x)) ∉ pt '' L := by
      rintro ⟨z, hz, he⟩
      obtain ⟨z', hz', he'⟩ := hy
      have : z = z' := OnePoint.coe_injective (he.trans he'.symm)
      exact (hL hz).2 (this ▸ hz')
    filter_upwards [hcont.eventually (hLs.isOpen_compl.mem_nhds hyL),
      self_mem_nhdsWithin] with w hw hwd hwL
    exact hw ⟨_, hwL, (hspec w hwd).symm⟩

theorem shorePieces {U : Window} {k : ℝ} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    {t : PlaneRay → ℝ} {M₁ : ExitPair U → Fld U}
    (h : CutMean k m J t M₁) (c r : ℚ) (hr : 0 < r) (hr' : r < 1) :
    ∃ E : ℕ → Set (ExitPair U),
      (∀ n, MeasurableSet[cutG J t] (E n) ∧ J (E n) < ⊤) ∧
      (∀ᵐ x ∂J, roomShore U r (seenShore t c x) → ∃ n, x ∈ E n) ∧
      ∀ n, ∀ᵐ x ∂J, x ∈ E n →
        bankChart (points (remWin t x)) r (seenShore t c x) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hr1 : (r:ℝ) < 1 := by exact_mod_cast hr'
  have hf := recordShore h c
  have ho : AEMeasurable (oldObs t) J := h.2.2.1
  have hR'm := ho.measurable_mk
  have hRR := ho.ae_eq_mk
  haveI : SigmaFinite (J.map (oldObs t)) := h.2.2.2.1
  set R' := ho.mk (oldObs t) with hR'
  set μ := J.map (oldObs t) with hμ
  have hVo : IsOpen (points U) := U.isOpen
  set L : ℕ → Set ℂ := fun n =>
    {z | ‖z‖ ≤ n ∧ ∀ w ∈ (points U)ᶜ, 1 / ((n:ℝ) + 1) ≤ dist z w} with hL
  have hLc : ∀ n, IsClosed (L n) := by
    intro n
    have he : L n = {z : ℂ | ‖z‖ ≤ n} ∩
        ⋂ w ∈ (points U)ᶜ, {z : ℂ | 1 / ((n:ℝ) + 1) ≤ dist z w} := by
      ext z
      simp [hL]
    rw [he]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_biInter fun w _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hLU : ∀ n, L n ⊆ points U := by
    intro n z hz
    by_contra hzU
    have h1 := hz.2 z hzU
    rw [dist_self] at h1
    have h2 : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    linarith
  have hexh : ∀ C : Set ℂ, IsCompact C → C ⊆ points U → ∃ n, C ⊆ L n := by
    intro C hC hCU
    obtain ⟨δ, hδ, hsub⟩ := hC.exists_cthickening_subset_open hVo hCU
    obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt B
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hδ
    refine ⟨max n₁ n₂, fun z hz => ⟨?_, fun w hw => ?_⟩⟩
    · exact (hB z hz).trans (hn₁.le.trans (by exact_mod_cast le_max_left n₁ n₂))
    · have h1 : 1 / (((max n₁ n₂ : ℕ):ℝ) + 1) ≤ 1 / ((n₂:ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : (n₂:ℝ) ≤ ((max n₁ n₂ : ℕ):ℝ) := by exact_mod_cast le_max_right n₁ n₂
        linarith
      have h2 : δ < dist z w := by
        by_contra h3
        refine hw (hsub (mem_cthickening_of_dist_le w z δ C hz ?_))
        rw [dist_comm]
        exact not_lt.1 h3
      linarith
  set G : ℕ → Set (ℂ → ℂ) := fun n =>
    {g | ∀ i, TopologicalSpace.denseSeq ℂ i ∈ halfDisk r →
      g (TopologicalSpace.denseSeq ℂ i) ∈ L n} with hG
  have hGm : ∀ n, MeasurableSet (G n) := by
    intro n
    have he : G n = ⋂ i, {g : ℂ → ℂ | TopologicalSpace.denseSeq ℂ i ∈ halfDisk r →
        g (TopologicalSpace.denseSeq ℂ i) ∈ L n} := by
      ext g
      simp [hG]
    rw [he]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : TopologicalSpace.denseSeq ℂ i ∈ halfDisk r
    · simp only [hi, true_implies]
      exact measurable_pi_apply (TopologicalSpace.denseSeq ℂ i) (hLc n).measurableSet
    · simp [hi]
  have hC : ∀ n, ∃ C : Set (ExitPair U), MeasurableSet[cutG J t] C ∧
      ∀ᵐ x ∂J, x ∈ seenShore t c ⁻¹' G n ↔ x ∈ C := fun n => hf.2 _ (hGm n)
  choose C hCm hCe using hC
  set F : ℕ → Set (ExitPair U) := fun j => R' ⁻¹' spanningSets μ j with hF
  have hFa : ∀ j, ∀ᵐ x ∂J, x ∈ F j ↔ x ∈ oldObs t ⁻¹' spanningSets μ j := by
    intro j
    filter_upwards [hRR] with x hx
    change R' x ∈ spanningSets μ j ↔ oldObs t x ∈ spanningSets μ j
    rw [hx]
  have hFm : ∀ j, MeasurableSet[cutG J t] (F j) := by
    intro j
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨hR'm (measurableSet_spanningSets μ j), oldObs t ⁻¹' spanningSets μ j, ?_, hFa j⟩
    exact ⟨_, measurableSet_spanningSets μ j, rfl⟩
  have hFfin : ∀ j, J (F j) < ⊤ := by
    intro j
    have h1 : J (F j) = J (oldObs t ⁻¹' spanningSets μ j) :=
      measure_congr (Filter.eventuallyEqSet_iff.2 (hFa j))
    rw [h1, ← Measure.map_apply_of_aemeasurable ho (measurableSet_spanningSets μ j)]
    exact measure_spanningSets_lt_top μ j
  refine ⟨fun n => C n.unpair.1 ∩ F n.unpair.2, fun n => ⟨(hCm _).inter (hFm _), ?_⟩, ?_, ?_⟩
  · exact (measure_mono inter_subset_right).trans_lt (hFfin _)
  · filter_upwards [ae_all_iff.2 hCe] with x hx hroom
    obtain ⟨n, hn⟩ := hexh _ hroom.2 hroom.1
    have hxG : x ∈ seenShore t c ⁻¹' G n := fun i hi =>
      hn (subset_closure (mem_image_of_mem _ hi))
    have hxu : R' x ∈ ⋃ j, spanningSets μ j := by rw [iUnion_spanningSets]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxu
    refine ⟨Nat.pair n j, ?_⟩
    simp only [Nat.unpair_pair]
    exact ⟨(hx n).1 hxG, hj⟩
  · intro n
    filter_upwards [hCe n.unpair.1, h.2.2.2.2.1] with x hx hreg hxE
    have hxG : x ∈ seenShore t c ⁻¹' G n.unpair.1 := hx.2 hxE.1
    rw [points_remWin_of_reg hreg]
    exact bankChart_shore hreg c hr0 hr1 (hLc _) (hLU _) hxG

end Items
end IGBlueprint.Lib.N27_1.Q025
