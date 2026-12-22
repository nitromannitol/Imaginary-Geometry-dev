import IGBlueprint.Lib.N30_2FinAeFine
import IGBlueprint.Lib.N30_2FinCode
import IGBlueprint.Lib.N26_1FinRead

/-!
# Node 30.2: the read-off of the mean in the plane
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal ContDiff

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N22_1Fin N25_1Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

/-- A constant changes nothing in the properties of the mean in the plane. -/
theorem PlaneGood.shift {ζ : ℕ → PlaneTest} {K : Set ℂ} {M : PlaneField} (hK : IsCompact K) (h : PlaneGood ζ K M) (c : ℝ) :
    PlaneGood ζ K (shift M c) := by
  have hv : ∀ {w}, w ∈ Kᶜ → hvalue (IGBlueprint.shift M c) w = hvalue M w + c := fun {w} hw =>
    HD.value_shift hK.isClosed.isOpen_compl (subset_univ _) h.harm c hw
  refine ⟨N30_2Ker.harmonicDist_shift h.harm c, fun k => ?_, fun L hL g r hg hgL => ?_, fun ε hε => ?_⟩
  · have h1 : InteractingSLE.Sobolev.negSobolevSq (1/8) (regular ⊤ fun _ => c) (ζ k) < ⊤ := by
      have he : regular ⊤ (fun _ => c) = Distribution.ofFun (⊤ : Window) (fun _ : ℂ => c) volume ⊤ := by
        ext φ
        rw [N25_2.regular_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _),
          Distribution.ofFun_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
        simp only [smul_eq_mul, mul_comm]
      rw [he]
      exact InteractingSLE.Sobolev.isLocNegSobolev_ofFun contDiffOn_const (by norm_num) (ζ k)
    exact lt_of_le_of_lt (InteractingSLE.Sobolev.negSobolevSq_add_le _ _ _ _)
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) (h.reg k), ENNReal.mul_lt_top (by simp) h1⟩)
  · have h0 : chartBound (fun _ => (0:ℝ)) r := fun u _ => ⟨1, one_pos, fun z _ => by
      rw [abs_zero, one_mul]; positivity⟩
    refine chartBound_of (c := c) (h.log L hL g r hg hgL) h0 fun w hw => ?_
    show hvalue _ (g w) = hvalue M (g w) - 0 + c
    rw [hv (hg.2.2.2.1 hw), sub_zero]
  · obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball (0:ℂ)
    have t1 : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have t2 : Tendsto (fun k : ℕ => (2:ℝ)^(2^k)) atTop atTop :=
      t1.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [h.far (ε/2) (half_pos hε), t1.eventually_ge_atTop (2 * |c| / ε), t2.eventually_ge_atTop ρ]
      with k h1 h2 h3 z hz
    have hzK : z ∈ Kᶜ := fun hh => by
      have := mem_ball_zero_iff.1 (hρ hh)
      rw [mem_sphere_zero_iff_norm.1 hz] at this
      linarith
    rw [hv hzK]
    have h4 := h1 z hz
    have h5 : |c| ≤ ε/2 * 2^k := by
      rw [div_le_iff₀ hε] at h2
      linarith
    calc |hvalue M z + c| ≤ |hvalue M z| + |c| := abs_add_le _ _
      _ ≤ _ := by linarith

variable {n m : ℕ} [NeZero n] {Ω : Type}

omit [NeZero n] in
/-- The reference integer is measurable. -/
theorem aemeas_ref [MeasurableSpace Ω] {P : Measure Ω} {d : Survey n} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n m} (hs : d.samples P h γ) (hsm : AEMeasurable s P) :
    AEMeasurable (fun x => ref d (γ x) (s x)) P := by
  obtain ⟨F, hF, he⟩ := N30_2FinG.exists_state d.b.U d.z m
  obtain ⟨h1, h2⟩ := N30_2FinG.ae_rays hs
  refine ((measurable_fst.comp (measurable_snd.comp hF)).comp_aemeasurable (h1.prodMk hsm)).congr ?_
  filter_upwards [h2] with x hx
  show (F (γ x, s x)).2.1 = _
  rw [he _ (N30_2FinG.gfam_of_rg hx)]
  rfl

/-- **The mean is read from the record, plane.** -/
theorem read_plane {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hP : StdAe P) (hPM : PlaneMean) (hPU : PlaneUnique) {p : Seed} {z : Fin n → ℂ} {θ : Fin n → ℝ}
    {h M : Ω → PlaneField} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} {A : Ω → Window} (hp : 0 < p.r)
    (hs : (⟨.plane p.r, p, z, θ⟩ : Survey n).samples P h γ) (hsm : AEMeasurable s P) (hG : G ≤ mΩ)
    (hR : AEMeasurable (fun x => Schedule.record ⊤ z (γ x) (s x) .all) P)
    (hSM : letI := mΩ; SplitMean (.plane p.r) P G h A M) (hA : ∀ᵐ x ∂P, ZBAdmissible (A x))
    {f : Fin n → ℚ → ℕ → Reports n → PlaneField} {μ : Ω → Fin n → ℚ → ℕ → PlaneField}
    (hF : ∀ᵐ x ∂P, Fine ⟨.plane p.r, p, z, θ⟩ f (μ x) (γ x) (s x) (M x)) :
    letI := mΩ; Recovers P (fun x => Schedule.record ⊤ z (γ x) (s x) .all)
      fun x => rel ⟨.plane p.r, p, z, θ⟩ (γ x) (s x) (M x) := by
  set d : Survey n := ⟨.plane p.r, p, z, θ⟩ with hd
  obtain ⟨S, _, _, c, dc, hc, hdc, hcd⟩ := std_rec (n := n) (m := m)
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have : Nonempty PlaneField := ⟨0⟩
  have hζ : ∀ k : ℕ, ∃ ζ : PlaneTest, EqOn ζ 1 (closedBall 0 k) := fun k => by
    obtain ⟨χ, -, h⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := (⊤ : Window)) (isCompact_closedBall (0:ℂ) k)
      (subset_univ _)
    exact ⟨χ, h⟩
  choose ζ hζ using hζ
  have hcompl : ∀ K : Set ℂ, points (⊤ : Window) \ K = Kᶜ := fun K => (compl_eq_univ_sdiff K).symm
  have hgood := hPM G P p.r h M A (fun x => cutSet d (γ x) (s x)) hp hG hs.2.2.2.2.2.1 hA hSM
    (hF.mono fun x hx => ⟨hx.cut_basic.1, hcompl _ ▸ hx.harm⟩) ζ
  have hMm : AEMeasurable (fun x => rel d (γ x) (s x) (M x)) P := by
    have h1 := aemeas_ref hs hsm
    have h2 : Measurable fun q : PlaneField × ℤ => IGBlueprint.shift q.1 (-(q.2 : ℝ) * p.r) :=
      measurable_from_prod_countable_left fun j =>
        N4_1.measurable_add_const (regular (⊤ : Window) fun _ => -(j : ℝ) * p.r)
    exact h2.comp_aemeasurable (hSM.2.1.prodMk h1)
  obtain ⟨g, hg, hge⟩ := N26_1Fin.inj_factor hP (F := fun x => c (Schedule.record ⊤ z (γ x) (s x) .all))
    (hc.comp_aemeasurable hR) hMm (c := id) (d := id) measurable_id measurable_id (ae_of_all _ fun _ => rfl)
    (hF.and hgood) (by
      rintro x ⟨F₁, g₁⟩ y ⟨F₂, g₂⟩ hxy
      have hxy' : Schedule.record d.b.U d.z (γ x) (s x) .all = Schedule.record d.b.U d.z (γ y) (s y) .all := by
        have r1 : dc (c (Schedule.record ⊤ z (γ x) (s x) .all)) = Schedule.record ⊤ z (γ x) (s x) .all :=
          hcd _ F₁.rec_mem
        have r2 : dc (c (Schedule.record ⊤ z (γ y) (s y) .all)) = Schedule.record ⊤ z (γ y) (s y) .all :=
          hcd _ F₂.rec_mem
        exact r1.symm.trans ((congrArg dc hxy).trans r2)
      have hKK := cutSet_eq F₁ F₂ hxy'
      obtain ⟨b1, -, b3, b4⟩ := F₁.cut_basic
      refine hPU ζ hζ (cutSet d (γ x) (s x)) _ _ b1 b4 b3 (g₁.shift b1 _) ?_ ?_
      · rw [hKK]; exact g₂.shift F₂.cut_basic.1 _
      · intro w _ a ha
        obtain ⟨O, h1, h2, -, h4⟩ := pair_near F₁ F₂ isConnected_univ hxy' w ha
        exact ⟨O, h1, h2, hcompl (cutSet d (γ x) (s x)) ▸ h4⟩)
  exact ⟨hR, fun L => g (c L), hg.comp hc, hge.mono fun x hx => hx.symm⟩

end IGBlueprint.Lib.N30_2Fin
