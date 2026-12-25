import IGBlueprint.Lib.N24_5DCore
import IGBlueprint.S28Loops
import IGBlueprint.S30MarkedData
import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.Lib.N27_5BankRegular
import IGBlueprint.Lib.N28_4Classes
import IGBlueprint.Lib.N28_4PathLimit
import IGBlueprint.Lib.N27_1PrefixMap
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N21_3Third

/-!
G19 for kappa in (8/3, 4), statements and proofs. One complete line almost surely surrounds every given point, so every
component of the complement of a complete line in the plane is bounded (IV, the radial loop lemma).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint
open Filter Topology Metric

private theorem domain_anti {a : PlaneRay} {s t : ℝ} (h : s ≤ t) : a.domain t ⊆ a.domain s := by
  unfold PlaneRay.domain unboundedComp PlaneRay.trace
  exact connectedComponentIn_mono _ (compl_subset_compl.2
    (image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 h)))))

private theorem isCompact_trace' {a : PlaneRay} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0))
    (t : ℝ) : IsCompact (a.trace t) := by
  refine isCompact_of_finite_subcover fun U hU hs => ?_
  obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hs (mem_insert _ _))
  obtain ⟨T, hT⟩ := eventually_atBot.1 (h0.eventually ((hU i0).mem_nhds hi0))
  have hsub : a.η '' Icc (min T t) t ⊆ ⋃ i, U i := by
    rintro x ⟨s, hs', rfl⟩
    exact hs (mem_insert_of_mem _ ⟨s, hs'.2, rfl⟩)
  obtain ⟨F, hF⟩ := (isCompact_Icc.image hc).elim_finite_subcover U hU hsub
  classical
  refine ⟨insert i0 F, ?_⟩
  rintro x (rfl | ⟨s, hs', rfl⟩)
  · exact mem_biUnion (Finset.mem_insert_self _ _) hi0
  · rcases le_total s (min T t) with h | h
    · exact mem_biUnion (Finset.mem_insert_self _ _) (hT s (h.trans (min_le_left _ _)))
    · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hF ⟨s, ⟨h, hs'⟩, rfl⟩)
      exact mem_biUnion (Finset.mem_insert_of_mem hi) hx

private abbrev Idx := ℚ × ℚ × ℚ

private def dsk (b : Idx) : Set ℂ := Metric.ball (⟨(b.1 : ℝ), (b.2.1 : ℝ)⟩ : ℂ) (b.2.2 : ℝ)

private theorem dsk_preconnected (b : Idx) : IsPreconnected (dsk b) :=
  (convex_ball _ _).isPreconnected

private theorem exists_dsk (y : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Idx, y ∈ dsk b ∧ dsk b ⊆ Metric.ball y ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show y.re - ε/8 < y.re + ε/8 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y.im - ε/8 < y.im + ε/8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  have hd : dist y (⟨(p:ℝ), (q:ℝ)⟩ : ℂ) ≤ ε/4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(y - (⟨(p:ℝ), (q:ℝ)⟩ : ℂ)).re| ≤ ε/8 := by
      rw [Complex.sub_re, abs_le]; constructor <;> (dsimp only; linarith)
    have h2 : |(y - (⟨(p:ℝ), (q:ℝ)⟩ : ℂ)).im| ≤ ε/8 := by
      rw [Complex.sub_im, abs_le]; constructor <;> (dsimp only; linarith)
    linarith
  refine ⟨(p, q, r), Metric.mem_ball.2 (lt_of_le_of_lt hd hr1), fun x hx => ?_⟩
  have hx' : dist x (⟨(p:ℝ), (q:ℝ)⟩ : ℂ) < r := Metric.mem_ball.1 hx
  rw [Metric.mem_ball]
  have := dist_triangle_right x y (⟨(p:ℝ), (q:ℝ)⟩ : ℂ)
  linarith

private theorem exists_chain {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V) {z w : ℂ}
    (hz : z ∈ V) (hw : w ∈ V) :
    ∃ F : Finset Idx, IsPreconnected (⋃ b ∈ F, dsk b) ∧ (∀ b ∈ F, dsk b ⊆ V) ∧
      z ∈ (⋃ b ∈ F, dsk b) ∧ w ∈ ⋃ b ∈ F, dsk b := by
  classical
  let S : Set ℂ := {y | ∃ F : Finset Idx, IsPreconnected (⋃ b ∈ F, dsk b) ∧ (∀ b ∈ F, dsk b ⊆ V) ∧
    z ∈ (⋃ b ∈ F, dsk b) ∧ y ∈ ⋃ b ∈ F, dsk b}
  have small : ∀ y ∈ V, ∃ b : Idx, y ∈ dsk b ∧ dsk b ⊆ V := by
    intro y hy
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hVo y hy
    obtain ⟨b, h1, h2⟩ := exists_dsk y hε
    exact ⟨b, h1, h2.trans h⟩
  have grow : ∀ b : Idx, dsk b ⊆ V → ∀ y ∈ dsk b, ∀ y' ∈ dsk b, y ∈ S → y' ∈ S := by
    rintro b hb y hy y' hy' ⟨F, h1, h2, h3, h4⟩
    refine ⟨insert b F, ?_, ?_, ?_, ?_⟩
    · rw [Finset.set_biUnion_insert]
      exact IsPreconnected.union y hy h4 (dsk_preconnected b) h1
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hb
      · exact h2 c hc
    · rw [Finset.set_biUnion_insert]; exact Or.inr h3
    · rw [Finset.set_biUnion_insert]; exact Or.inl hy'
  have hzS : z ∈ S := by
    obtain ⟨b, h1, h2⟩ := small z hz
    refine ⟨{b}, ?_, ?_, ?_, ?_⟩
    · rw [Finset.set_biUnion_singleton]; exact dsk_preconnected b
    · intro c hc; rw [Finset.mem_singleton.1 hc]; exact h2
    · rw [Finset.set_biUnion_singleton]; exact h1
    · rw [Finset.set_biUnion_singleton]; exact h1
  have hS : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    have hyV : y ∈ V := by
      obtain ⟨F, -, h2, -, h4⟩ := hy
      obtain ⟨b, hb, h⟩ := mem_iUnion₂.1 h4
      exact h2 b hb h
    obtain ⟨b, h1, h2⟩ := small y hyV
    exact ⟨dsk b, fun y' hy' => grow b h2 y h1 y' hy' hy, Metric.isOpen_ball, h1⟩
  have hT : IsOpen (V \ S) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨b, h1, h2⟩ := small y hy.1
    exact ⟨dsk b, fun y' hy' => ⟨h2 hy', fun h => hy.2 (grow b h2 y' hy' y h1 h)⟩,
      Metric.isOpen_ball, h1⟩
  suffices w ∈ S from this
  by_contra hwS
  have hcov : V ⊆ S ∪ (V \ S) := fun x hx => by
    by_cases h : x ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  obtain ⟨x, -, hx, hx'⟩ := hVc S (V \ S) hS hT hcov ⟨z, hz, hzS⟩ ⟨w, hw, hw, hwS⟩
  exact hx'.2 hx

private def meets (r : ℝ) : Set PlaneRay := {a | ∃ z : ℂ, ‖z‖ < r ∧ pt z ∈ a.domain 0}

private def chained (r : ℝ) : Set PlaneRay :=
  ⋂ N : ℕ, ⋃ F : Finset Idx, ⋃ (_ : IsPreconnected (⋃ b ∈ F, dsk b) ∧
      (∃ x ∈ ⋃ b ∈ F, dsk b, ‖x‖ < r) ∧ ∃ y ∈ ⋃ b ∈ F, dsk b, (N:ℝ) < ‖y‖),
    ⋂ b ∈ F, ({_a : PlaneRay | (0:ℂ) ∉ dsk b} ∩
      ⋂ q : ℚ, ⋂ (_ : (q:ℝ) ≤ 0), (fun a : PlaneRay => a.η q) ⁻¹' (dsk b)ᶜ)

private theorem measurableSet_chained (r : ℝ) : MeasurableSet (chained r) := by
  have hm : ∀ s : ℝ, Measurable fun a : PlaneRay => a.η s := fun s => by
    have h : Measurable fun a : PlaneRay => (a.U, a.X, a.η,
        decide (Continuous a.U ∧ Continuous a.η), decide (Continuous a.X)) :=
      Measurable.of_comap_le le_rfl
    exact (measurable_pi_apply s).comp h.snd.snd.fst
  unfold chained
  refine .iInter fun N => .iUnion fun F => .iUnion fun _ =>
    Finset.measurableSet_biInter F fun b _ => ?_
  refine (MeasurableSet.const _).inter (.iInter fun q => .iInter fun _ => ?_)
  exact hm q (show MeasurableSet (dsk b) from Metric.isOpen_ball.measurableSet).compl

private theorem mem_chained_iff {a : PlaneRay} (hc : Continuous a.η) (h0 : Tendsto a.η atBot (𝓝 0))
    (r : ℝ) : a ∈ chained r ↔ a ∈ meets r := by
  have hK : IsCompact (a.trace 0) := isCompact_trace' hc h0 0
  have key : ∀ b : Idx, ((0:ℂ) ∉ dsk b ∧ ∀ q : ℚ, (q:ℝ) ≤ 0 → a.η q ∉ dsk b) ↔
      dsk b ⊆ (a.trace 0)ᶜ := by
    intro b
    constructor
    · rintro ⟨h1, h2⟩ x hx (rfl | ⟨s, hs, rfl⟩)
      · exact h1 hx
      · have ho : IsOpen (a.η ⁻¹' dsk b) := (show IsOpen (dsk b) from Metric.isOpen_ball).preimage hc
        obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 ho s hx
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - e < s by linarith)
        have hs' : s ≤ 0 := hs
        refine h2 q (hq2.le.trans hs') (hsub ?_)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
    · intro h
      exact ⟨fun h0' => h h0' (mem_insert _ _), fun q hq hx => h hx (mem_insert_of_mem _ ⟨q, hq, rfl⟩)⟩
  have hmem : a ∈ chained r ↔ ∀ N : ℕ, ∃ F : Finset Idx, (IsPreconnected (⋃ b ∈ F, dsk b) ∧
      (∃ x ∈ ⋃ b ∈ F, dsk b, ‖x‖ < r) ∧ ∃ y ∈ ⋃ b ∈ F, dsk b, (N:ℝ) < ‖y‖) ∧
      ∀ b ∈ F, dsk b ⊆ (a.trace 0)ᶜ := by
    unfold chained
    rw [mem_iInter]
    refine forall_congr' fun N => ?_
    rw [mem_iUnion]
    refine exists_congr fun F => ?_
    rw [mem_iUnion, exists_prop]
    refine and_congr_right' ?_
    rw [mem_iInter₂]
    refine forall₂_congr fun b _ => ?_
    rw [← key b]
    simp only [mem_inter_iff, mem_setOf_eq, mem_iInter, mem_preimage, mem_compl_iff]
  rw [hmem]
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
  have hR0 : 0 ≤ R := by
    have h := hR (show (0:ℂ) ∈ a.trace 0 from mem_insert _ _)
    simpa using h
  have ray : ∀ y : ℂ, R < ‖y‖ → pt y ∈ unboundedComp (a.trace 0) := by
    intro y hy
    refine Lib.N27_5.mem_unboundedComp_of_unbounded fun hb => ?_
    have hy0 : 0 < ‖y‖ := hR0.trans_lt hy
    have hcont : Continuous fun s : ℝ => (s:ℂ) * y := by fun_prop
    have hL : (fun s : ℝ => (s:ℂ) * y) '' Ici 1 ⊆ connectedComponentIn (a.trace 0)ᶜ y := by
      refine IsPreconnected.subset_connectedComponentIn (isPreconnected_Ici.image _ hcont.continuousOn)
        ⟨1, self_mem_Ici, by simp⟩ ?_
      rintro _ ⟨s, hs, rfl⟩ h
      have h1 := hR h
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hs)] at h1
      have : ‖y‖ ≤ s * ‖y‖ := le_mul_of_one_le_left (norm_nonneg _) hs
      linarith
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hL)
    have h1 := hC _ ⟨max 1 (C / ‖y‖ + 1), le_max_left (1:ℝ) _, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h1
    have h2 : (C / ‖y‖ + 1) * ‖y‖ ≤ C :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hy0.le) h1
    rw [add_mul, div_mul_cancel₀ _ hy0.ne', one_mul] at h2
    linarith
  constructor
  · intro h
    obtain ⟨N, hN⟩ := exists_nat_gt R
    obtain ⟨F, ⟨hF, ⟨x, hx, hxr⟩, y, hy, hyN⟩, hsub⟩ := h N
    refine ⟨x, hxr, ?_⟩
    have hU : (⋃ b ∈ F, dsk b) ⊆ (a.trace 0)ᶜ := iUnion₂_subset hsub
    have hpy := ray y (hN.trans hyN)
    have hsub' : pt '' (⋃ b ∈ F, dsk b) ⊆ unboundedComp (a.trace 0) := by
      unfold unboundedComp at hpy ⊢
      rw [connectedComponentIn_eq hpy]
      refine (hF.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hy) ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      have : v = u := OnePoint.coe_injective hvu
      exact hU hu (this ▸ hv)
    exact hsub' (mem_image_of_mem _ hx)
  · rintro ⟨z, hzr, hz⟩ N
    have hnb := Lib.N27_5.unbounded_of_mem_unboundedComp hK hz
    have hzV : z ∈ (a.trace 0)ᶜ := by
      by_contra h
      exact hnb (by rw [connectedComponentIn_eq_empty h]; exact Bornology.isBounded_empty)
    have : ∃ w ∈ connectedComponentIn (a.trace 0)ᶜ z, (N:ℝ) < ‖w‖ := by
      by_contra! h
      exact hnb (isBounded_iff_forall_norm_le.2 ⟨N, h⟩)
    obtain ⟨w, hw, hwN⟩ := this
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_chain (hK.isClosed.isOpen_compl.connectedComponentIn)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hzV) hw
    exact ⟨F, ⟨h1, ⟨z, h3, hzr⟩, w, h4, hwN⟩,
      fun b hb => (h2 b hb).trans (connectedComponentIn_subset _ _)⟩

private theorem mem_unboundedComp_mul {K : Set ℂ} (hK : IsCompact K) {c z : ℂ} (hc : c ≠ 0)
    (hz : pt z ∈ unboundedComp K) : pt (c * z) ∈ unboundedComp ((fun x => c * x) '' K) := by
  refine Lib.N27_5.mem_unboundedComp_of_unbounded fun hb => ?_
  have hnb := Lib.N27_5.unbounded_of_mem_unboundedComp hK hz
  have hzK : z ∈ Kᶜ := by
    by_contra h
    exact hnb (by rw [connectedComponentIn_eq_empty h]; exact Bornology.isBounded_empty)
  have hsub : (fun x => c * x) '' connectedComponentIn Kᶜ z ⊆
      connectedComponentIn ((fun x => c * x) '' K)ᶜ (c * z) := by
    refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ (continuous_const_mul c).continuousOn)
      (mem_image_of_mem _ (mem_connectedComponentIn hzK)) ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have : y = x := mul_left_cancel₀ hc hyx
    exact connectedComponentIn_subset _ _ hx (this ▸ hy)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  refine hnb (isBounded_iff_forall_norm_le.2 ⟨C / ‖c‖, fun x hx => ?_⟩)
  rw [le_div_iff₀ (norm_pos_iff.2 hc), mul_comm, ← norm_mul]
  exact hC _ (mem_image_of_mem _ hx)


/-- The self-touching whole-plane ray almost surely leaves every disk about its start outside its unbounded
complementary component. With `p = Seed.flow k 0 0` the two bounds on `p` are `8/3 < k < 4`. -/
theorem ray_swallows_disks (p : Seed) (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ a ∂p.rayLaw, ∀ R : ℝ, ∃ t : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → pt z ∉ a.domain t := by
  have hP := Lib.N21_3.rayLaw_planeLaw p hp
  have : IsProbabilityMeasure p.rayLaw := hP.1
  have hgen : ∀ᵐ a ∂p.rayLaw, Continuous a.η ∧ Tendsto a.η atBot (𝓝 0) := by
    filter_upwards [hP.2.1] with a ha
    refine ⟨continuous_iff_continuousAt.2 fun s => ?_, (ha.1 0).1⟩
    exact ((ha.1 (s+1)).2.2.1).continuousAt (Iic_mem_nhds (by linarith))
  obtain ⟨⟨Z, -, hZ⟩, -⟩ := IGBlueprint.n28_1 p hp hk hc
  have hsmall : ∀ᵐ a ∂p.rayLaw, ∃ m : ℕ, a ∉ meets (1/((m:ℝ)+1)) := by
    filter_upwards [hZ, hgen] with a ha hg
    obtain ⟨n, hn⟩ := (ha.2.eventually (eventually_le_atBot 0)).exists
    obtain ⟨s, u, -, hcl, -⟩ := ha.1 n
    obtain ⟨-, -, -, hrest⟩ := hcl
    obtain ⟨h0C, hunb, hdom⟩ := hrest
    have hC : IsCompact (a.η '' Icc u (Z n a)) := isCompact_Icc.image hg.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl 0 h0C
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨m, ?_⟩
    rintro ⟨z, hz, hzd⟩
    have hzd' := domain_anti hn hzd
    rw [hdom] at hzd'
    have hnb := Lib.N27_5.unbounded_of_mem_unboundedComp hC hzd'
    have hz' : z ∈ connectedComponentIn (a.η '' Icc u (Z n a))ᶜ 0 :=
      (convex_ball (0:ℂ) ε).isPreconnected.subset_connectedComponentIn (mem_ball_self hε) hball
        (mem_ball_zero_iff.2 (hz.trans hm))
    rw [← connectedComponentIn_eq hz'] at hnb
    exact hunb (Lib.N27_5.mem_unboundedComp_of_unbounded hnb)
  have hnm : ∀ r, NullMeasurableSet (meets r) p.rayLaw := fun r =>
    (measurableSet_chained r).nullMeasurableSet.congr (eventuallyEq_set.2 (by
      filter_upwards [hgen] with a ha
      exact mem_chained_iff ha.1 ha.2 r))
  have hlim : Tendsto (fun m : ℕ => p.rayLaw (meets (1/((m:ℝ)+1)))) atTop (𝓝 0) := by
    have hanti : Antitone fun m : ℕ => meets (1/((m:ℝ)+1)) := by
      rintro m n h a ⟨z, hz, hd⟩
      exact ⟨z, hz.trans_le (Nat.one_div_le_one_div h), hd⟩
    have h0 : p.rayLaw (⋂ m : ℕ, meets (1/((m:ℝ)+1))) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hsmall] with a ha h
      obtain ⟨m, hm⟩ := ha
      exact hm (mem_iInter.1 h m)
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun m => hnm _) hanti ⟨0, measure_ne_top _ _⟩
  have hB : ∀ n : ℕ, p.rayLaw {a | ∀ t : ℝ, ∃ z : ℂ, ‖z‖ ≤ n ∧ pt z ∈ a.domain t} = 0 := by
    intro n
    refine le_antisymm (ge_of_tendsto' hlim fun m => ?_) zero_le'
    set t : ℝ := Real.log (((n:ℝ)+1) * ((m:ℝ)+1)) with ht
    have haem : AEMeasurable (fun a : PlaneRay => a.viewedAt t) p.rayLaw :=
      (IGBlueprint.Lib.N24_5.measurable_viewedAt t).aemeasurable
    calc p.rayLaw _ ≤ p.rayLaw ((fun a : PlaneRay => a.viewedAt t) ⁻¹' meets (1/((m:ℝ)+1))) := by
          refine measure_mono_ae ?_
          filter_upwards [hgen] with a ha hb
          obtain ⟨z, hz, hd⟩ := hb t
          have hc0 : (Real.exp (-t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
          have he : Real.exp (-t) = (((n:ℝ)+1) * ((m:ℝ)+1))⁻¹ := by
            rw [ht, Real.exp_neg, Real.exp_log (by positivity)]
          show ∃ w : ℂ, ‖w‖ < 1/((m:ℝ)+1) ∧ pt w ∈ (a.viewedAt t).domain 0
          refine ⟨(Real.exp (-t) : ℂ) * z, ?_, ?_⟩
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), he,
              inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            have hm0 : (0:ℝ) < (m:ℝ)+1 := by positivity
            nlinarith [mul_lt_mul_of_pos_right (show ‖z‖ < (n:ℝ)+1 by linarith) hm0]
          · have htr : (a.viewedAt t).trace 0 = (fun x => (Real.exp (-t) : ℂ) * x) '' a.trace t := by
              unfold PlaneRay.trace PlaneRay.viewedAt
              rw [image_insert_eq, mul_zero]
              congr 1
              rw [image_image]
              ext x
              constructor
              · rintro ⟨s, hs, rfl⟩
                have hs' : s ≤ 0 := hs
                exact ⟨s + t, by show s + t ≤ t; linarith, rfl⟩
              · rintro ⟨s, hs, rfl⟩
                have hs' : s ≤ t := hs
                exact ⟨s - t, by show s - t ≤ 0; linarith, by simp⟩
            unfold PlaneRay.domain
            rw [htr]
            exact mem_unboundedComp_mul (isCompact_trace' ha.1 ha.2 t) hc0 hd
      _ ≤ (p.rayLaw.map fun a => a.viewedAt t) (meets (1/((m:ℝ)+1))) := Measure.le_map_apply haem _
      _ = p.rayLaw (meets (1/((m:ℝ)+1))) := by rw [(hP.2.2 t).1]
  have h := ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hB n)
  filter_upwards [h] with a ha R
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have h1 := ha n
  simp only [mem_setOf_eq, not_forall, not_exists, not_and] at h1
  obtain ⟨t, ht⟩ := h1
  exact ⟨t, fun z hz => ht z (hz.trans hn)⟩

/-- Every component of the complement of each complete line of a plane family is bounded. -/
theorem line_components_bounded {ι Ω : Type} [Countable ι] [MeasurableSpace Ω] (b : Background)
    (hb : b.U = ⊤) (k : ℝ) (hk : 8 / 3 < k) (hk4 : k < 4) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld b.U) (γ : Ω → ι → Ray) (hf : RayFamily b (.flow k 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i, ∀ w ∉ closure (Ray.rangeAt b.U (z i) (γ x i)),
      Bornology.IsBounded (connectedComponentIn (closure (Ray.rangeAt b.U (z i) (γ x i)))ᶜ w) := by
  refine ae_all_iff.2 fun i => ?_
  set p : Seed := .flow k 0 0 with hp
  have hq : p.q = k := rfl
  have hρ : p.ρ = 2 - k := by simp [hp, Seed.flow]
  have hgood : p.good := ⟨by rw [hq]; linarith, by rw [hρ]; linarith⟩
  have hc : p.ρ < avoid p.q := by rw [hρ, hq]; unfold avoid; linarith
  have hq4 : p.q < 4 := by rw [hq]; exact hk4
  obtain ⟨-, -, hs⟩ := hf.2.2.2.1 i
  dsimp only at hs
  rw [if_pos hb] at hs
  obtain ⟨e, hl, hae⟩ := hs
  have hnice := Lib.N28_4.ae_nice_of_law hgood hq4 hl
  have hsw : ∀ᵐ x ∂P, ∀ R : ℝ, ∃ t : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → pt z ∉ (e x).domain t := by
    have h1 := ray_swallows_disks p hgood hq4 hc
    rw [← Lib.N24_5.map_fst_entrance hgood] at h1
    have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
    rw [← hl.2] at h2
    exact ae_of_ae_map hl.1 h2
  filter_upwards [hnice, hsw, hae] with x hn hx hx' w hw
  obtain ⟨j, -, hγ⟩ := hx'
  have hγ' : γ x i = ((e x).addIndex j).sequence := hγ
  have hg : (e x).generated := hn.1
  have hcont : Continuous (e x).η := hn.2.1
  have hT := Lib.N28_4.tendsto_exitTime hg hcont (hg 0).1
  have hfin : ∀ n, (Ray.geometry ⊤ (z i) (((e x).addIndex j).sequence) n).finiteTrace =
      insert (z i) ((fun t => (e x).η t + z i) '' Iic ((e x).exitTime (exhauster ⊤ n))) := by
    intro n
    have : Ray.geometry ⊤ (z i) (((e x).addIndex j).sequence) n =
        ((e x).prefixTo ((e x).exitTime (exhauster ⊤ n))).map (translate (z i)) := by
      show (Ray.code (around ⊤ (z i)) _ n).map (translate (z i)) = _
      rw [Lib.N27_5.around_top, Lib.N26_3.plane_paths hg hcont j n]
      rfl
    rw [this, Lib.N27_1.PrefixMap.finiteTrace_prefixTo_map (hg _) (z i)]
  have hmem : ∀ t, ∀ v ∈ (e x).trace t, v + z i ∈ Ray.rangeAt b.U (z i) (γ x i) := by
    intro t v hv
    rw [hb, hγ']
    rcases hv with rfl | ⟨s, -, rfl⟩
    · refine mem_iUnion.2 ⟨0, ?_⟩
      rw [hfin, zero_add]
      exact mem_insert _ _
    · obtain ⟨n, hn'⟩ := (hT.eventually_ge_atTop s).exists
      refine mem_iUnion.2 ⟨n, ?_⟩
      rw [hfin]
      exact mem_insert_of_mem _ ⟨s, hn', rfl⟩
  by_contra hnb
  obtain ⟨t, ht⟩ := hx ‖w - z i‖
  refine ht _ le_rfl ?_
  refine Lib.N27_5.mem_unboundedComp_of_unbounded fun hbd => hnb ?_
  have hsub : (fun v => v - z i) '' connectedComponentIn (closure (Ray.rangeAt b.U (z i) (γ x i)))ᶜ w ⊆
      connectedComponentIn ((e x).trace t)ᶜ (w - z i) := by
    have hcs : Continuous fun v : ℂ => v - z i := by fun_prop
    refine (isPreconnected_connectedComponentIn.image _ hcs.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hw)) ?_
    rintro _ ⟨v, hv, rfl⟩ hvt
    have h1 := hmem t _ hvt
    rw [sub_add_cancel] at h1
    exact connectedComponentIn_subset _ _ hv (subset_closure h1)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hbd.subset hsub)
  refine isBounded_iff_forall_norm_le.2 ⟨C + ‖z i‖, fun v hv => ?_⟩
  have h1 := hC _ (mem_image_of_mem _ hv)
  have h2 := norm_le_norm_sub_add v (z i)
  linarith

/-- In a plane survey with at least one line disclosed completely, every component of the complement is bounded. -/
theorem survey_components_bounded {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}
    (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (hU : d.b.U = ⊤) (ho : d.ordinary)
    (hk : 8 / 3 < d.p.q) :
    ∀ᵐ x ∂P, (∃ j, (r.s x j).atCut = .full) → ∀ w ∈ points (r.complement x),
      Bornology.IsBounded (connectedComponentIn (points (r.complement x)) w) := by
  obtain ⟨⟨-, hq4, -, hfam⟩, -⟩ := hr
  rw [show d.p = Seed.flow d.p.q 0 0 from ho] at hfam
  have h := line_components_bounded d.b hU d.p.q hk hq4 P d.z d.θ r.h r.γ hfam
  filter_upwards [h] with x hx hfull w hw
  obtain ⟨j, hj⟩ := hfull
  have hpts : points (r.complement x) =
      (closure (⋃ i, (r.s x i).seen d.b.U d.z (r.γ x)))ᶜ := by
    show interior (points d.b.U \ Schedule.union d.b.U d.z (r.γ x) (r.s x)) = _
    have hu : points d.b.U = univ := by rw [hU]; rfl
    rw [Schedule.union, hu, univ_inter, ← compl_eq_univ_diff, isClosed_closure.isOpen_compl.interior_eq]
  have hsub : Ray.rangeAt d.b.U (d.z (r.s x j).label) (r.γ x (r.s x j).label) ⊆
      ⋃ i, (r.s x i).seen d.b.U d.z (r.γ x) := by
    refine subset_trans ?_ (subset_iUnion _ j)
    unfold Request.seen
    rw [hj]
    exact subset_rfl
  have hm := closure_mono hsub
  rw [hpts] at hw ⊢
  have hb := hx (r.s x j).label w (fun h => hw (hm h))
  exact hb.subset (connectedComponentIn_mono _ (compl_subset_compl.2 hm))


end IGBlueprint.PrintedIV
