import IGBlueprint.Lib.N34_3_Future
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.ContourCells

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Node 34.4, both halves of the contour are in their open sides at dense times -/

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3

theorem mem_sideRun_left (c : Contour) (z : ℂ) {t : ℝ} (ht : t ≤ c.through z) :
    pt (c.η t) ∈ sideRun c z (-1) '' unitInterval := by
  set s := c.through z - t with hs
  have hs0 : 0 ≤ s := sub_nonneg.2 ht
  have h1 : (0:ℝ) < 1+s := by linarith
  have hlt : s/(1+s) < 1 := (div_lt_one h1).2 (by linarith)
  refine ⟨s/(1+s), ⟨div_nonneg hs0 h1.le, hlt.le⟩, ?_⟩
  have h2 : 1 - s/(1+s) = 1/(1+s) := by
    rw [eq_div_iff h1.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1.ne']
    ring
  have h3 : c.through z + (-1)*(s/(1+s))/(1-s/(1+s)) = t := by
    rw [h2]
    have : (-1)*(s/(1+s))/(1/(1+s)) = -s := by field_simp
    rw [this, hs]
    ring
  change (if s/(1+s) < 1 then _ else _) = _
  rw [if_pos hlt, h3]

/-- The past side is met in every earlier time interval. -/
theorem dense_past_times {c : Contour} (hc : c.atArea) (z : ℂ) (A B : Curve)
    (hcb : c.commonBoundary z A B) :
    ∀ a b : ℝ, a < b → b ≤ c.through z →
      ∃ t ∈ Ioo a b, c.η t ∈ points (c.openSide z .left) := by
  intro a b hab hb
  by_contra hcon
  have hcont : Continuous c.η := hc.1.1
  set a' := a + (b-a)/3 with ha'
  set b' := a + 2*(b-a)/3 with hb'
  have haa : a < a' := by rw [ha']; linarith
  have hab' : a' < b' := by rw [ha', hb']; linarith
  have hbb : b' < b := by rw [hb']; linarith
  have hsub : c.interval a' b' ⊆
      ⋃ n : ℕ, c.interval a (c.through z) ∩ c.interval (c.through z) (c.through z + n) := by
    rintro _ ⟨t, ht, rfl⟩
    have hta : a < t := haa.trans_le ht.1
    have htb : t < b := ht.2.trans_lt hbb
    have ht0 : t ≤ c.through z := htb.le.trans hb
    have hni : c.η t ∉ interior (c.side z .left).finiteTrace := by
      intro h
      exact hcon ⟨t, ⟨hta, htb⟩, h⟩
    have hcl : c.η t ∈ closure (c.side z .left).finiteTrace := by
      refine subset_closure ?_
      change pt (c.η t) ∈ (c.side z .left).trace
      rw [side_trace hc.1 z .left]
      exact mem_sideRun_left c z ht0
    have hfr : c.η t ∈ frontier (pt ⁻¹' (c.side z .left).trace) := ⟨hcl, hni⟩
    have hopen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
    rw [← hopen.preimage_frontier_eq_frontier_preimage OnePoint.continuous_coe] at hfr
    have hS : pt (c.η t) ∈ frontier (c.side z .right).trace := by
      rw [hcb.2.1 .right, ← hcb.2.1 .left]
      exact hfr
    have hclosed : IsClosed (c.side z .right).trace := by
      rw [side_trace hc.1 z .right]
      exact (isCompact_Icc.image_of_continuousOn
        (continuousOn_sideRun hc.1 z (Or.inl rfl))).isClosed
    have hr : pt (c.η t) ∈ (c.side z .right).trace := hclosed.frontier_subset hS
    rw [side_trace hc.1 z .right] at hr
    rcases sideRun_right c z hr with h | ⟨w, ⟨s, hs, hsw⟩, hw⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    have hwt : w = c.η t := OnePoint.coe_injective hw
    obtain ⟨n, hn⟩ := exists_nat_ge (s - c.through z)
    refine mem_iUnion.2 ⟨n, ⟨t, ⟨hta.le, ht0⟩, rfl⟩,
      ⟨s, ⟨hs, by linarith⟩, hsw.trans hwt⟩⟩
  have hnull : volume (⋃ n : ℕ,
      c.interval a (c.through z) ∩ c.interval (c.through z) (c.through z + n)) = 0 := by
    refine measure_iUnion_null fun n => volume_past_future hc (hab.le.trans hb) ?_
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h0 := measure_mono_null hsub hnull
  rw [hc.2.2 a' b' hab'.le, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- The half of the contour read away from `z` is the side run itself. -/
theorem outward_eq (c : Contour) (z : ℂ) (e : Side) :
    c.outward z e = Curve.ofFun (sideRun c z e.sign) := by
  cases e
  · change (Curve.ofFun (sideRun c z (Side.left).sign)).rev.rev = _
    exact N14_1.rev_rev_curve _
  · rfl

/-- A dense set of good raw parameters stays dense in the normalized parameter. -/
theorem dense_run {p : RawCurve} (h01 : p 0 ≠ p 1) {V : Set Sph}
    (hD : Dense {u : unitInterval | p u ∈ V}) :
    unitInterval ⊆ closure {s | s ∈ unitInterval ∧ (Curve.ofRaw p).run s ∈ V} := by
  have hL : 0 < Curve.clock p 1 := N15_1.clock_pos_of h01
  have hd : Dense (N4_3Rep.Phi p '' {u : unitInterval | p u ∈ V}) :=
    (N4_3Rep.Phi_surj p hL).denseRange.dense_image (N4_3Rep.Phi_continuous p) hD
  have hsub : (Subtype.val : unitInterval → ℝ) '' (N4_3Rep.Phi p '' {u | p u ∈ V}) ⊆
      {s | s ∈ unitInterval ∧ (Curve.ofRaw p).run s ∈ V} := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨(N4_3Rep.Phi p u).2, ?_⟩
    rw [N15_1.run_ofRaw_Phi hL u]
    exact hu
  intro s hs
  have h1 : (⟨s, hs⟩ : unitInterval) ∈ closure (N4_3Rep.Phi p '' {u | p u ∈ V}) := hd _
  exact closure_mono hsub (image_closure_subset_closure_image continuous_subtype_val
    (mem_image_of_mem _ h1))

/-- Good times in every time interval on one side give dense good raw parameters. -/
theorem dense_side {c : Contour} (z : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {V : Set ℂ}
    (hD : ∀ s1 s2 : ℝ, 0 ≤ s1 → s1 < s2 → ∃ s ∈ Ioo s1 s2, c.η (c.through z + σ*s) ∈ V) :
    Dense {u : unitInterval | sideRun c z σ u ∈ pt '' V} := by
  rw [Metric.dense_iff]
  intro u r hr
  obtain ⟨u1, u2, h0, h12, h21, hsub⟩ : ∃ u1 u2 : ℝ, 0 ≤ u1 ∧ u1 < u2 ∧ u2 < 1 ∧
      ∀ v ∈ Ioo u1 u2, |v - (u:ℝ)| < r := by
    have hu0 := u.2.1
    have hu1 := u.2.2
    set m := min r (1/2) with hm
    have hm0 : 0 < m := lt_min hr (by norm_num)
    have hmr : m ≤ r := min_le_left _ _
    have hmh : m ≤ 1/2 := min_le_right _ _
    by_cases h : (u:ℝ) ≤ 1/2
    · refine ⟨u, u + m/2, hu0, by linarith, by linarith, fun v hv => ?_⟩
      rw [abs_lt]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · refine ⟨u - m, u - m/2, by linarith, by linarith, by linarith, fun v hv => ?_⟩
      rw [abs_lt]
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have d1 : 0 < 1 - u1 := by linarith
  have d2 : 0 < 1 - u2 := by linarith
  have hlt : u1/(1-u1) < u2/(1-u2) := by
    rw [div_lt_div_iff₀ d1 d2]
    nlinarith
  obtain ⟨s, hs, hV⟩ := hD _ _ (div_nonneg h0 d1.le) hlt
  have hs0 : 0 < s := (div_nonneg h0 d1.le).trans_lt hs.1
  have h1s : (0:ℝ) < 1+s := by linarith
  set v := s/(1+s) with hv
  have hv0 : 0 ≤ v := div_nonneg hs0.le h1s.le
  have hv1 : v < 1 := (div_lt_one h1s).2 (by linarith)
  have hvl : u1 < v := by
    rw [hv, lt_div_iff₀ h1s]
    have := (div_lt_iff₀ d1).1 hs.1
    nlinarith
  have hvr : v < u2 := by
    rw [hv, div_lt_iff₀ h1s]
    have := (lt_div_iff₀ d2).1 hs.2
    nlinarith
  have hs' : σ*v/(1-v) = σ*s := by
    have h2 : 1 - v = 1/(1+s) := by
      rw [hv, eq_div_iff h1s.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1s.ne']
      ring
    rw [h2, hv]
    field_simp
  refine ⟨⟨v, hv0, hv1.le⟩, ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact hsub v ⟨hvl, hvr⟩
  · change sideRun c z σ v ∈ pt '' V
    refine ⟨_, hV, ?_⟩
    unfold sideRun
    rw [if_pos hv1, hs']

/-- The times of one half of the contour in its open side are dense. -/
theorem open_times_of_facts {c : Contour} (hc : c.atArea) (z : ℂ) (A B : Curve)
    (hcb : c.commonBoundary z A B) (e : Side) :
    unitInterval ⊆ closure {s : ℝ | s ∈ unitInterval ∧
      (c.outward z e).run s ∈ onSphere (c.openSide z e)} := by
  have hσ : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  have hcont := continuousOn_sideRun hc.1 z hσ
  have hD : ∀ s1 s2 : ℝ, 0 ≤ s1 → s1 < s2 →
      ∃ s ∈ Ioo s1 s2, c.η (c.through z + e.sign*s) ∈ points (c.openSide z e) := by
    intro s1 s2 h1 h12
    cases e
    · obtain ⟨t, ht, hV⟩ := dense_past_times hc z A B hcb (c.through z - s2) (c.through z - s1)
        (by linarith) (by linarith)
      refine ⟨c.through z - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      have : c.through z + (Side.left).sign*(c.through z - t) = t := by
        simp only [Side.sign]; ring
      rw [this]
      exact hV
    · obtain ⟨t, ht, hV⟩ := dense_future hc z A B hcb (c.through z + s1) (c.through z + s2)
        (by linarith) (by linarith)
      refine ⟨t - c.through z, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      have : c.through z + (Side.right).sign*(t - c.through z) = t := by
        simp only [Side.sign]; ring
      rw [this]
      exact hV
  let p : RawCurve := ⟨fun u => sideRun c z e.sign u, hcont.restrict⟩
  have hp : c.outward z e = Curve.ofRaw p := by
    rw [outward_eq]
    exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  have h01 : p 0 ≠ p 1 := by
    have h0 : p 0 = pt (c.η (c.through z + e.sign*0/(1-0))) := by
      change sideRun c z e.sign 0 = _
      exact if_pos (by norm_num)
    have h1 : p 1 = pole := by
      change sideRun c z e.sign 1 = _
      exact if_neg (lt_irrefl _)
    rw [h0, h1]
    exact OnePoint.coe_ne_infty _
  rw [hp]
  exact dense_run h01 (dense_side z hσ hD)

variable {Ω : Type} [MeasurableSpace Ω]

/-- The ordinary contour of a sampled field is parametrized by area. -/
theorem ae_atArea (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (hk : 2 < k) (hu : k < 4)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L) :
    ∀ᵐ x ∂P, (ordinaryContour k (h x)).atArea := by
  have hk0 : 0 < k := by linarith
  have hflow : flowing k := ⟨hk0, hu⟩
  have hper : (Seed.flow k 0 0).r = period k := by
    obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 < q ∧ k = q^2 :=
      ⟨Real.sqrt k, Real.sqrt_pos.2 hk0, (Real.sq_sqrt hk0.le).symm⟩
    have hs : Real.sqrt (q^2) = q := Real.sqrt_sq hq.le
    have hl' : lam (q^2) = π / q := by
      show π / Real.sqrt (q^2) = π / q
      rw [hs]
    have hc' : chi (q^2) = 2/q - q/2 := by
      show 2 / Real.sqrt (q^2) - Real.sqrt (q^2) / 2 = 2/q - q/2
      rw [hs]
    have hpr : (Seed.flow (q^2) 0 0).r = (4 - q^2) * (π/q) := by
      show (2 - q^2 + fullTurn*0/lam (q^2) + 2) * lam (q^2) = _
      rw [hl']; ring
    rw [hpr]
    show _ = 2 * π * chi (q^2)
    rw [hc']
    field_simp
    ring
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hrpos : 0 < period k := by
    have := N21_2.seed_r_pos hgood
    rwa [hper] at this
  have hlaw : HasLawOn P h (Background.plane (period k)).law := hl.2.1
  have hbg : (Background.plane (period k)).law = (wpField (period k)).map (fun x => x.rep) := by
    rw [← hper]
    exact N28_3.plane_background_law hgood
  have hrep : Measurable (fun x : WPField (period k) => x.rep) := N21_2.measurable_rep hrpos
  have hred : Measurable (reduceField (period k)) := N21_2.measurable_reduce _
  have hm : AEMeasurable (fun x => reduceField (period k) (h x)) P :=
    hred.comp_aemeasurable hlaw.1
  have hY : P.map (fun x => reduceField (period k) (h x)) = wpField (period k) := by
    have h1 : (P.map h).map (reduceField (period k)) =
        P.map (fun x => reduceField (period k) (h x)) :=
      AEMeasurable.map_map_of_aemeasurable hred.aemeasurable hlaw.1
    have h2 : P.map h = (wpField (period k)).map (fun x => x.rep) := hlaw.2.trans hbg
    have h3 : ((wpField (period k)).map (fun x => x.rep)).map (reduceField (period k)) =
        wpField (period k) := by
      rw [Measure.map_map hred hrep]
      conv_rhs => rw [← Measure.map_id (μ := wpField (period k))]
      congr 1
      funext x
      exact N21_2.reduce_rep hrpos x
    exact h1.symm.trans ((congrArg (Measure.map (reduceField (period k))) h2).trans h3)
  obtain ⟨hver, hae⟩ := h32_2 k hflow
  have harea : ∀ᵐ x ∂P, (ordinaryContour k (h x)).atArea := by
    have h1 : ∀ᵐ c ∂(wpField (period k)).map (planeContour k), c.atArea ∧ c.centered := hae
    have h2 := ae_of_ae_map hver.1.aemeasurable h1
    rw [← hY] at h2
    filter_upwards [ae_of_ae_map hm h2] with x hx
    exact hx.1
  exact harea

/-- Both halves of the contour are in their open sides at a dense set of times. -/
theorem open_times_dense (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h32_2 : ∀ (k : ℝ), flowing k →
      ContourVersion k (planeContour k) ∧ ∀ᵐ c ∂contourLaw k, c.atArea ∧ c.centered)
    (h32_3 : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
      (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray), flowing k →
      IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      let H₀ := reduceField (period k) ∘ h
      let c := planeContour k ∘ H₀
      let Z := fun x => ((L x).ground,(L x).companion (R x))
      let H₁ := fun x => (L x).groundField (.flow k 0 0) (h x)
      (∀ᵐ x ∂P, (c x).commonBoundary z (planeBranch z (L x)) (planeBranch z (R x))) ∧
      Recovers P (fun x => (c x).side z .left)
        (fun x => (planeBranch z (L x), planeBranch z (R x))) ∧
      Recovers P H₀ c ∧ Recovers P c H₀ ∧ wallSplit P Z H₁ c z)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    ∀ᵐ x ∂P, ∀ e : Side, unitInterval ⊆ closure {s : ℝ | s ∈ unitInterval ∧
      ((ordinaryContour k (h x)).outward z e).run s
        ∈ onSphere ((ordinaryContour k (h x)).openSide z e)} := by
  have hflow : flowing k := ⟨by linarith, hu⟩
  have harea := ae_atArea k P z h L h32_2 hk hu hl
  have hcb := (h32_3 k P z h L R hflow hp hl hr).1
  filter_upwards [harea, hcb] with x ha hb
  intro e
  exact open_times_of_facts ha z _ _ hb e

end IGBlueprint.Lib.N34_4
