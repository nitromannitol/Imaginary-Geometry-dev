import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N30_1Disk
import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N33_1FinDsk
import IGBlueprint.Lib.N59_2FinBase
import IGBlueprint.Lib.ExtYuBranch
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N1_1Join
import DL78.PiecesGlue
import IGBlueprint.Lib.N14_4ChartLaw
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N78_2Measure
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N77_4DeformGap
import IGBlueprint.Lib.N77_4DeformPole
import IGBlueprint.Lib.N77_4DeformCurve
import IGBlueprint.Lib.N29_1SideTranslate
import IGBlueprint.Lib.N29_5FinOrd
import QuantumZipper.Proofs.GFF.K3.Conformal
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import IGBlueprint.S77Ordered
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinCell
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N77_4StubLift
import IGBlueprint.Lib.N80_4MapAnalytic

/-! Piece F of `glue_means` (`chambers_exist` of PiecesGlue), from three named facts. By c5. -/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

section StaysSection
noncomputable section

/-! A simple path which avoids the unbounded walls of a disk and ends in the closed disk stays in it. -/
namespace IGBlueprint.Stays
open Set Filter Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

/-- An unbounded connected set off a Jordan curve does not come near the inside. -/
theorem side_hits {J V : Set ℂ} (hJ : IsJordanCurve J) (Vc : IsPreconnected V) (Vu : ¬ IsBounded V)
    (dj : Disjoint V J) {y : ℂ} (y1 : y ∈ jordanIn J) (y2 : y ∈ closure V) : False := by
  obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 y2 _ (isOpen_jordanIn hJ) y1
  rcases subset_jordanIn_or_subset_jordanOut hJ Vc (Set.subset_compl_iff_disjoint_right.2 dj) with h | h
  · exact Vu ((isBounded_jordanIn hJ).subset h)
  · exact Set.disjoint_left.1 (disjoint_jordanIn_jordanOut J) z1 (h z2)

theorem path_stays {ι : Type*} {v : ℂ → ℂ} (hvc : ContinuousOn v (closedBall 0 1))
    (hvi : InjOn v (closedBall 0 1)) (hvo : IsOpen (v '' ball 0 1)) (V : ι → Set ℂ)
    (Vc : ∀ i, IsPreconnected (V i)) (Vu : ∀ i, ¬ IsBounded (V i))
    (Vd : ∀ i, Disjoint (V i) (v '' closedBall 0 1)) (cover : v '' sphere 0 1 ⊆ ⋃ i, closure (V i))
    {w : ℝ → ℂ} (wc : ContinuousOn w (Icc 0 1)) (wi : InjOn w (Icc 0 1))
    (wd : ∀ i, Disjoint (V i) (w '' Icc 0 1))
    (w0 : w 0 ∈ v '' closedBall 0 1) (w1 : w 1 ∈ v '' closedBall 0 1) :
    w '' Icc 0 1 ⊆ v '' closedBall 0 1 := by
  set K := v '' closedBall (0 : ℂ) 1 with hK
  have Kc : IsClosed K := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hvc).isClosed
  rintro _ ⟨t, ht, rfl⟩
  by_contra out
  have c1 : IsCompact (Icc 0 t ∩ w ⁻¹' K) :=
    isCompact_Icc.of_isClosed_subset
      ((wc.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc Kc) inter_subset_left
  have c2 : IsCompact (Icc t 1 ∩ w ⁻¹' K) :=
    isCompact_Icc.of_isClosed_subset
      ((wc.mono (Icc_subset_Icc_left ht.1)).preimage_isClosed_of_isClosed isClosed_Icc Kc) inter_subset_left
  set t1 := sSup (Icc 0 t ∩ w ⁻¹' K) with e1
  set t2 := sInf (Icc t 1 ∩ w ⁻¹' K) with e2
  have m1 : t1 ∈ Icc 0 t ∩ w ⁻¹' K := c1.sSup_mem ⟨0, ⟨le_rfl, ht.1⟩, w0⟩
  have m2 : t2 ∈ Icc t 1 ∩ w ⁻¹' K := c2.sInf_mem ⟨1, ⟨ht.2, le_rfl⟩, w1⟩
  have l1 : t1 < t := lt_of_le_of_ne m1.1.2 fun h => out (h ▸ m1.2)
  have l2 : t < t2 := lt_of_le_of_ne m2.1.1 fun h => out (h.symm ▸ m2.2)
  have gap : ∀ s ∈ Ioo t1 t2, w s ∉ K := by
    intro s hs h
    rcases le_total s t with q | q
    · have : s ≤ t1 := le_csSup c1.bddAbove ⟨⟨m1.1.1.trans hs.1.le, q⟩, h⟩
      exact absurd hs.1 (not_lt.2 this)
    · have : t2 ≤ s := csInf_le c2.bddBelow ⟨⟨q, hs.2.le.trans m2.1.2⟩, h⟩
      exact absurd hs.2 (not_lt.2 this)
  have i1 : t1 ∈ Icc (0 : ℝ) 1 := ⟨m1.1.1, m1.1.2.trans ht.2⟩
  have i2 : t2 ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans m2.1.1, m2.1.2⟩
  have t12 : t1 < t2 := l1.trans l2
  set w' : ℝ → ℂ := fun r => w (t1 + r * (t2 - t1)) with ew
  have maps : MapsTo (fun r : ℝ => t1 + r * (t2 - t1)) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨by nlinarith [hr.1, i1.1], by nlinarith [hr.2, i2.2]⟩
  have hw' : IsArcFrom w' (w t1) (w t2) := by
    refine ⟨wc.comp (by fun_prop) maps, ?_, by simp [ew], by simp [ew]⟩
    intro a ha b hb h
    have := wi (maps ha) (maps hb) h
    exact mul_right_cancel₀ (sub_ne_zero.2 t12.ne') (add_left_cancel this)
  have outer : arcInt w' ⊆ Kᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    exact gap _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have inw : arc w' ⊆ w '' Icc 0 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_image_of_mem w (maps hr)
  have bd : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ K → (∀ U ∈ 𝓝 s, ∃ s' ∈ U, s' ∈ Ioo t1 t2) →
      ∃ a ∈ sphere (0 : ℂ) 1, v a = w s := by
    intro s hs hsK near
    obtain ⟨a, ha, e⟩ := hsK
    refine ⟨a, ?_, e⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.1 ha) (not_lt.1 fun h => ?_)
    have hb : w s ∈ v '' ball 0 1 := ⟨a, mem_ball_zero_iff.2 h, e⟩
    have ev : ∀ᶠ s' in 𝓝[Icc 0 1] s, w s' ∈ v '' ball 0 1 := (wc s hs) (hvo.mem_nhds hb)
    obtain ⟨O, Oo, sO, hO⟩ := mem_nhdsWithin.1 ev
    obtain ⟨s', s'O, s'g⟩ := near O (Oo.mem_nhds sO)
    have s'I : s' ∈ Icc (0 : ℝ) 1 := ⟨i1.1.trans s'g.1.le, s'g.2.le.trans i2.2⟩
    exact gap s' s'g (image_mono ball_subset_closedBall (hO ⟨s'O, s'I⟩))
  have near1 : ∀ U ∈ 𝓝 t1, ∃ s' ∈ U, s' ∈ Ioo t1 t2 := by
    intro U hU
    have h : t1 ∈ closure (Ioo t1 t2) := by
      rw [closure_Ioo t12.ne]
      exact ⟨le_rfl, t12.le⟩
    exact mem_closure_iff_nhds.1 h U hU
  have near2 : ∀ U ∈ 𝓝 t2, ∃ s' ∈ U, s' ∈ Ioo t1 t2 := by
    intro U hU
    have h : t2 ∈ closure (Ioo t1 t2) := by
      rw [closure_Ioo t12.ne]
      exact ⟨t12.le, le_rfl⟩
    exact mem_closure_iff_nhds.1 h U hU
  obtain ⟨a, ha, ea⟩ := bd t1 i1 m1.2 near1
  obtain ⟨b, hb, eb⟩ := bd t2 i2 m2.2 near2
  have ab : a ≠ b := fun h => t12.ne (wi i1 i2 (by rw [← ea, ← eb, h]))
  obtain ⟨u, u', hu, hu', uu, cov, -⟩ := IGBlueprint.Lib.N30_1Disk.disk_crosscut ha hb ab
  have su : arc u ⊆ sphere 0 1 := cov ▸ subset_union_left
  have su' : arc u' ⊆ sphere 0 1 := cov ▸ subset_union_right
  have mk : ∀ z : ℝ → ℂ, IsArcFrom z a b → arc z ⊆ sphere 0 1 →
      IsArcFrom (v ∘ z) (w t1) (w t2) ∧ arc (v ∘ z) = v '' arc z := by
    intro z hz sz
    have mz : MapsTo z (Icc 0 1) (closedBall 0 1) := fun r hr =>
      sphere_subset_closedBall (sz (mem_image_of_mem z hr))
    refine ⟨⟨hvc.comp hz.1 mz, ?_, ?_, ?_⟩, by rw [arc, image_comp]⟩
    · intro p hp q hq h
      exact hz.2.1 hp hq (hvi (mz hp) (mz hq) h)
    · show v (z 0) = _
      rw [hz.2.2.1, ea]
    · show v (z 1) = _
      rw [hz.2.2.2, eb]
  obtain ⟨hp, ap⟩ := mk u hu su
  obtain ⟨hq, aq⟩ := mk u' hu' su'
  have Jeq : arc (v ∘ u) ∪ arc (v ∘ u') = v '' sphere 0 1 := by
    rw [ap, aq, ← image_union, cov]
  have pK : arc (v ∘ u) ⊆ K := by
    rw [ap]; exact image_mono (su.trans sphere_subset_closedBall)
  have qK : arc (v ∘ u') ⊆ K := by
    rw [aq]; exact image_mono (su'.trans sphere_subset_closedBall)
  have pq : arc (v ∘ u) ∩ arc (v ∘ u') ⊆ {w t1, w t2} := by
    rw [ap, aq]
    rintro _ ⟨⟨c, hc, rfl⟩, ⟨d, hd, e⟩⟩
    have : d = c := hvi (sphere_subset_closedBall (su' hd)) (sphere_subset_closedBall (su hc)) e
    subst this
    rcases uu ⟨hc, hd⟩ with h | h
    · exact Or.inl (by rw [h, ea])
    · rw [mem_singleton_iff] at h
      exact Or.inr (by rw [h, eb]; rfl)
  have wK : ∀ z : ℝ → ℂ, arc z ⊆ K → arc z ∩ arc w' ⊆ {w t1, w t2} := by
    rintro z zK c ⟨hc, r, hr, rfl⟩
    rcases hr.1.eq_or_lt with h0 | h0
    · exact Or.inl (by rw [← h0]; exact hw'.2.2.1)
    rcases hr.2.eq_or_lt with h1 | h1
    · exact Or.inr (by rw [h1]; exact hw'.2.2.2)
    exact absurd (zK hc) (outer ⟨r, ⟨h0, h1⟩, rfl⟩)
  have disj : ∀ i, ∀ z : ℝ → ℂ, arc z ⊆ K → Disjoint (V i) (arc z ∪ arc w') := fun i z zK =>
    Disjoint.union_right ((Vd i).mono_right zK) ((wd i).mono_right inw)
  have wall : ∀ z z' : ℝ → ℂ, IsArcFrom z (w t1) (w t2) → IsArcFrom z' (w t1) (w t2) →
      arc z' ⊆ K → arc z ⊆ v '' sphere 0 1 → arc z' ∩ arc w' ⊆ {w t1, w t2} →
      arcInt z ⊆ jordanIn (arc z' ∪ arc w') → False := by
    intro z z' hz hz' zK zJ zw h
    obtain ⟨y, hy⟩ : (arcInt z).Nonempty := nonempty_arcInt
    obtain ⟨i, hi⟩ := mem_iUnion.1 (cover (zJ (arcInt_subset_arc hy)))
    exact side_hits (isJordanCurve_arc_union hz' hw' zw) (Vc i) (Vu i) (disj i z' zK) (h hy) hi
  have pJ : arc (v ∘ u) ⊆ v '' sphere 0 1 := Jeq ▸ subset_union_left
  have qJ : arc (v ∘ u') ⊆ v '' sphere 0 1 := Jeq ▸ subset_union_right
  rcases exists_arcInt_subset_jordanIn hp hq hw' pq (wK _ pK) (wK _ qK) with h | h | h
  · rw [Jeq, ← IGBlueprint.Lib.N30_1DiskEmbedding.image_disk_eq_jordanIn hvc hvi hvo] at h
    obtain ⟨y, hy⟩ : (arcInt w').Nonempty := nonempty_arcInt
    exact outer hy (image_mono ball_subset_closedBall (h hy))
  · exact wall _ _ hp hq qK pJ (wK _ qK) h
  · exact wall _ _ hq hp pK qJ (wK _ pK) h

/-! The closed disk of a strip chart. -/

theorem cdisc_le {z : ℂ} (hz : ‖z‖ ≤ 1) : pt z ∈ closure disc := by
  have : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.2 hz
  exact image_closure_subset_closure_image (f := pt) OnePoint.continuous_coe (mem_image_of_mem pt this)

theorem chart_disk {f : SphereMap} {U : Set Sph} {x y : Sph} (hf : StripChart f U x y) :
    ∃ k : ℂ → Sph, ContinuousOn k (closedBall 0 1) ∧ InjOn k (closedBall 0 1) ∧
      k '' ball 0 1 = U ∧ x ∈ k '' closedBall 0 1 ∧ y ∈ k '' closedBall 0 1 := by
  obtain ⟨⟨⟨hu, fc⟩, hx, hy⟩, fi⟩ := hf
  have bij : BijOn f half U := hu.2.2.1
  have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have chalf : ∀ z : ℂ, pt z ∈ closure half ↔ 0 ≤ z.im := fun z => IGBlueprint.Lib.ExtYu.mem_Hbar_iff
  have maps : ∀ z ∈ closedBall (0 : ℂ) 1, diskToHalf Complex.I (pt z) ∈ closure half := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    by_cases h1 : z = 1
    · subst h1
      simp only [diskToHalf, pt, OnePoint.elim_some, ite_true]
      exact IGBlueprint.Lib.N1_1.pole_mem_closure_half
    · rw [IGBlueprint.Lib.N33_1Fin.diskToHalf_pt h1, chalf, IGBlueprint.Lib.N33_1Fin.dh_im]
      have h2 : Complex.normSq z ≤ 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      exact div_nonneg (mul_nonneg hI.le (by linarith)) (Complex.normSq_nonneg _)
  have inj : InjOn (fun z => diskToHalf Complex.I (pt z)) (closedBall (0 : ℂ) 1) := by
    intro a _ b _ h
    change diskToHalf Complex.I (pt a) = diskToHalf Complex.I (pt b) at h
    by_cases h1 : a = 1 <;> by_cases h2 : b = 1
    · rw [h1, h2]
    · rw [IGBlueprint.Lib.N33_1Fin.diskToHalf_pt h2, h1] at h
      simp [diskToHalf, pt, pole] at h
    · rw [IGBlueprint.Lib.N33_1Fin.diskToHalf_pt h1, h2] at h
      simp [diskToHalf, pt, pole] at h
    · rw [IGBlueprint.Lib.N33_1Fin.diskToHalf_pt h1, IGBlueprint.Lib.N33_1Fin.diskToHalf_pt h2] at h
      have h3 := OnePoint.coe_injective h
      rw [← IGBlueprint.Lib.N33_1Fin.hd_dh hI (sub_ne_zero.2 (Ne.symm h1)), h3,
        IGBlueprint.Lib.N33_1Fin.hd_dh hI (sub_ne_zero.2 (Ne.symm h2))]
  have img : (fun z => diskToHalf Complex.I (pt z)) '' ball (0 : ℂ) 1 = half := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have z1 : z ≠ 1 := fun h => IGBlueprint.Lib.N33_1Fin.one_sub_ne hz (by rw [h, sub_self])
      exact ⟨_, IGBlueprint.Lib.N33_1Fin.dh_mem hI hz, (IGBlueprint.Lib.N33_1Fin.diskToHalf_pt z1).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      have y0 : 0 < y.im := hy
      have ne : y - star Complex.I ≠ 0 := fun h => by
        have := congrArg Complex.im h
        simp at this
        linarith
      set z := IGBlueprint.Lib.N33_1Fin.hd Complex.I y with hz
      have e : IGBlueprint.Lib.N33_1Fin.dh Complex.I z = y := IGBlueprint.Lib.N33_1Fin.dh_hd hI ne
      have z1 : z ≠ 1 := by
        intro h
        rw [h] at e
        unfold IGBlueprint.Lib.N33_1Fin.dh at e
        rw [sub_self, div_zero] at e
        rw [← e] at y0
        simp at y0
      have im := IGBlueprint.Lib.N33_1Fin.dh_im (u := Complex.I) (z := z)
      rw [e, Complex.I_im, one_mul] at im
      rw [im] at y0
      have pos : 0 < 1 - Complex.normSq z := by
        by_contra hn
        exact absurd y0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (Complex.normSq_nonneg _)))
      refine ⟨z, ?_, ?_⟩
      · rw [mem_ball_zero_iff]
        rw [Complex.normSq_eq_norm_sq] at pos
        nlinarith [norm_nonneg z]
      · show diskToHalf Complex.I (pt z) = pt y
        rw [IGBlueprint.Lib.N33_1Fin.diskToHalf_pt z1, e]
  refine ⟨fun z => f (diskToHalf Complex.I (pt z)), ?_, ?_, ?_, ?_, ?_⟩
  · exact fc.comp ((IGBlueprint.Lib.N59_2Fin.continuous_diskToHalf _ hI).comp OnePoint.continuous_coe).continuousOn
      maps
  · intro a ha b hb e
    exact inj ha hb (fi (maps a ha) (maps b hb) e)
  · rw [← bij.image_eq, ← img, image_image]
  · have ne : (0 : ℂ) - star Complex.I ≠ 0 := by simp
    set z := IGBlueprint.Lib.N33_1Fin.hd Complex.I 0 with hz
    have zn : ‖z‖ ≤ 1 := by
      have : z = -1 := by
        rw [hz]
        unfold IGBlueprint.Lib.N33_1Fin.hd
        have i0 : Complex.I ≠ 0 := Complex.I_ne_zero
        simp [i0, neg_div]
      simp [this]
    have z1 : z ≠ 1 := by
      intro h
      have := IGBlueprint.Lib.N33_1Fin.dh_hd (y := (0 : ℂ)) hI ne
      rw [← hz, h] at this
      unfold IGBlueprint.Lib.N33_1Fin.dh at this
      have e : z = -1 := by
        rw [hz]
        unfold IGBlueprint.Lib.N33_1Fin.hd
        simp [Complex.I_ne_zero, neg_div]
      rw [h] at e
      norm_num at e
    refine ⟨z, mem_closedBall_zero_iff.2 zn, ?_⟩
    show f (diskToHalf Complex.I (pt z)) = x
    rw [IGBlueprint.Lib.N33_1Fin.diskToHalf_pt z1, IGBlueprint.Lib.N33_1Fin.dh_hd hI ne]
    exact hx
  · refine ⟨1, mem_closedBall_zero_iff.2 (by simp), ?_⟩
    show f (diskToHalf Complex.I (pt 1)) = y
    rw [show diskToHalf Complex.I (pt 1) = pole by simp [diskToHalf, pt]]
    exact hy

/-- A bounded open region with a strip chart: its closure holds both marked points, and a simple path which
avoids the walls of the region and has its ends in the closure stays there. -/
theorem region_stays {f : SphereMap} {x y : Sph} {U0 : Set ℂ} (hf : StripChart f (pt '' U0) x y)
    (Uo : IsOpen U0) (Ub : IsBounded U0) :
    x ∈ pt '' closure U0 ∧ y ∈ pt '' closure U0 ∧
    ∀ {ι : Type} (V : ι → Set ℂ), (∀ i, IsPreconnected (V i)) → (∀ i, ¬ IsBounded (V i)) →
      (∀ i, Disjoint (V i) (closure U0)) → closure U0 \ U0 ⊆ (⋃ i, closure (V i)) →
      ∀ w : ℝ → ℂ, ContinuousOn w (Icc 0 1) → InjOn w (Icc 0 1) → (∀ i, Disjoint (V i) (w '' Icc 0 1)) →
        w 0 ∈ closure U0 → w 1 ∈ closure U0 → w '' Icc 0 1 ⊆ closure U0 := by
  obtain ⟨k, kc, ki, kU, kx, ky⟩ := chart_disk hf
  have Kc : IsCompact (pt '' closure U0) := Ub.isCompact_closure.image OnePoint.continuous_coe
  have cl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball (0 : ℂ) one_ne_zero
  have into : k '' closedBall 0 1 ⊆ pt '' closure U0 := by
    have h1 : k '' closure (ball 0 1) ⊆ closure (k '' ball 0 1) := by
      refine ContinuousOn.image_closure ?_
      rwa [cl]
    rw [cl, kU] at h1
    exact h1.trans (closure_minimal (image_mono subset_closure) Kc.isClosed)
  set v : ℂ → ℂ := fun z => value (k z) with hv
  have kv : ∀ z ∈ closedBall (0 : ℂ) 1, k z = pt (v z) := by
    intro z hz
    obtain ⟨a, -, e⟩ := into (mem_image_of_mem k hz)
    rw [hv]; show k z = pt (value (k z)); rw [← e]; rfl
  have vc : ContinuousOn v (closedBall 0 1) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact kc.congr fun z hz => (kv z hz).symm
  have vi : InjOn v (closedBall 0 1) := fun a ha b hb h =>
    ki ha hb (by rw [kv a ha, kv b hb, h])
  have vU : v '' ball 0 1 = U0 := by
    apply OnePoint.coe_injective.image_injective
    change pt '' (v '' ball 0 1) = pt '' U0
    rw [← kU, image_image]
    exact image_congr fun z hz => (kv z (ball_subset_closedBall hz)).symm
  have vK : v '' closedBall 0 1 = closure U0 := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, ha, e⟩ := into (mem_image_of_mem k hz)
      have : a = v z := OnePoint.coe_injective (e.trans (kv z hz))
      exact this ▸ ha
    · rw [← vU]
      exact closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn vc).isClosed
  have back : k '' closedBall 0 1 ⊆ pt '' closure U0 := into
  refine ⟨back kx, back ky, ?_⟩
  intro ι V Vc Vu Vd cover w wc wi wd w0 w1
  rw [← vK] at w0 w1 ⊢
  refine path_stays vc vi (vU.symm ▸ Uo) V Vc Vu (fun i => vK ▸ Vd i) ?_ wc wi wd w0 w1
  rintro _ ⟨z, hz, rfl⟩
  have zc := sphere_subset_closedBall hz
  refine cover ⟨vK ▸ mem_image_of_mem v zc, ?_⟩
  rw [← vU]
  rintro ⟨a, ha, e⟩
  have : a = z := vi (ball_subset_closedBall ha) zc e
  rw [this, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hz] at ha
  exact lt_irrefl _ ha

end IGBlueprint.Stays


end
end StaysSection

/-! `passes` of the 78.2 root, for every point common to the two pieces. -/
section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint

noncomputable section

open Complex Metric

open IGBlueprint.Lib

open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-! ### Lines and poles (copied from the modules N77_4DeformGap, N77_4DeformCurve, N77_4DeformPole) -/

/-- A path on `[0, 1]`, continued by horizontal rays. -/
def extPath (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  u (max 0 (min 1 t)) + ((min t 0 + max (t - 1) 0 : ℝ) : ℂ)

theorem extPath_left (u : ℝ → ℂ) {t : ℝ} (h : t ≤ 0) : extPath u t = u 0 + (t : ℂ) := by
  rw [extPath, min_eq_right (h.trans zero_le_one), max_eq_left h, min_eq_left h,
    max_eq_right (by linarith), add_zero]

theorem extPath_mid (u : ℝ → ℂ) {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : extPath u t = u t := by
  rw [extPath, min_eq_right h.2, max_eq_right h.1, min_eq_right h.1,
    max_eq_right (by linarith [h.2] : t - 1 ≤ 0), add_zero, ofReal_zero, add_zero]

theorem extPath_right (u : ℝ → ℂ) {t : ℝ} (h : 1 ≤ t) :
    extPath u t = u 1 + ((t - 1 : ℝ) : ℂ) := by
  rw [extPath, min_eq_left h, max_eq_right zero_le_one, min_eq_right (zero_le_one.trans h),
    max_eq_left (by linarith : (0 : ℝ) ≤ t - 1), zero_add]

/-- A simple path from the base point `h i` of the strip to its right edge. -/
structure Cross (m h : ℝ) (u : ℝ → ℂ) : Prop where
  cont : ContinuousOn u (Icc 0 1)
  inj : InjOn u (Icc 0 1)
  zero : u 0 = (h : ℂ) * Complex.I
  re : ∀ t ∈ Icc (0 : ℝ) 1, (u t).re ∈ Icc 0 m
  one : (u 1).re = m

variable {m h : ℝ} {u : ℝ → ℂ}

theorem Cross.re_left (H : Cross m h u) {t : ℝ} (ht : t ≤ 0) : (extPath u t).re = t := by
  rw [extPath_left u ht, H.zero]
  simp

theorem Cross.re_right (H : Cross m h u) {t : ℝ} (ht : 1 ≤ t) :
    (extPath u t).re = m + (t - 1) := by
  rw [extPath_right u ht, add_re, H.one, ofReal_re]

theorem Cross.properLine (hm : 0 < m) (H : Cross m h u) : ProperLine (extPath u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (H.cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).add ?_
    exact continuous_ofReal.comp ((continuous_id.min continuous_const).add
      ((continuous_id.sub continuous_const).max continuous_const))
  · have key : ∀ s t, s ≤ t → extPath u s = extPath u t → s = t := by
      intro s t hst e
      have er := congrArg Complex.re e
      rcases le_or_gt t 0 with t0 | t0
      · rwa [H.re_left (hst.trans t0), H.re_left t0] at er
      rcases le_or_gt 1 s with s1 | s1
      · rw [H.re_right s1, H.re_right (s1.trans hst)] at er
        linarith
      rcases le_or_gt s 0 with s0 | s0
      · rw [H.re_left s0] at er
        rcases le_or_gt t 1 with t1 | t1
        · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1⟩
          rw [extPath_mid u htI] at er
          have hs0 : s = 0 := le_antisymm s0 (er ▸ (H.re t htI).1)
          subst hs0
          rw [extPath_mid u (left_mem_Icc.2 zero_le_one), extPath_mid u htI] at e
          exact H.inj (left_mem_Icc.2 zero_le_one) htI e
        · rw [H.re_right t1.le] at er
          linarith
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨s0.le, s1.le⟩
      rcases le_or_gt t 1 with t1 | t1
      · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨t0.le, t1⟩
        rw [extPath_mid u hsI, extPath_mid u htI] at e
        exact H.inj hsI htI e
      · rw [H.re_right t1.le, extPath_mid u hsI] at er
        linarith [(H.re s hsI).2]
    intro s t e
    rcases le_total s t with c | c
    · exact key s t c e
    · exact (key t s c e.symm).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (H.re_left ht).symm
  · have : Tendsto (fun t : ℝ => m + (t - 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact (H.re_right ht).symm

/-- The planar path of a curve. -/
def uc (X : Curve) : ℝ → ℂ := fun t => value (X.run t)

theorem run_eq_pt {X : Curve} (h : pole ∉ X.trace) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    X.run t = pt (uc X t) := by
  have hp : X.run t ≠ pole := fun e => h ⟨t, ht, e⟩
  unfold uc
  induction hx : X.run t using OnePoint.rec with
  | infty => exact absurd hx hp
  | coe z => rfl

theorem continuousOn_uc {X : Curve} (h : pole ∉ X.trace) : ContinuousOn (uc X) (Icc 0 1) := by
  have hpt : Topology.IsEmbedding (fun z : ℂ => (z : Sph)) := OnePoint.isOpenEmbedding_coe.isEmbedding
  rw [hpt.isInducing.continuousOn_iff]
  exact (N17_2Window.continuous_run X).continuousOn.congr fun t ht => (run_eq_pt h ht).symm

theorem cross_uc {X : Curve} {m h : ℝ} (hm : 0 < m) (hX : X.Simple) (hp : pole ∉ X.trace)
    (h0 : X.start = pt ((h:ℂ)*I)) (h1 : X.finish ∈ pt '' {z : ℂ | z.re = m})
    (ht : X.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})) : Cross m h (uc X) where
  cont := continuousOn_uc hp
  inj := fun s hs t ht' e => hX hs ht' (by rw [run_eq_pt hp hs, run_eq_pt hp ht', e])
  zero := by
    show value X.start = _
    rw [h0]
    rfl
  re := fun t ht' => by
    have h2 : (uc X t : Sph) ∈ closure ((fun z : ℂ => (z : Sph)) '' {z : ℂ | z.re ∈ Ioo 0 m}) := by
      have : X.run t ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := ht ⟨t, ht', rfl⟩
      rw [run_eq_pt hp ht'] at this
      exact this
    have h3 : uc X t ∈ closure {z : ℂ | z.re ∈ Ioo 0 m} := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.closure_eq_preimage_closure_image]
      exact h2
    have e : {z : ℂ | z.re ∈ Ioo 0 m} = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne] at h3
    exact h3
  one := by
    obtain ⟨z, hz, e⟩ := h1
    have : uc X 1 = z := by
      show value X.finish = z
      rw [← e]
      rfl
    rw [this]
    exact hz


/-- The three numbers of an annular cut which the planar argument uses. -/
structure Frame where
  modulus : ℝ
  driver : ℝ
  force : ℝ

namespace Frame

def oneEdge (I : Frame) := pt '' {z : ℂ | z.re = I.modulus}

def strip (I : Frame) := pt '' {z : ℂ | z.re ∈ Ioo 0 I.modulus}

def start (I : Frame) (s : Bool) := pt ((if s then I.force else I.driver)*Complex.I)

def extendedLine (A : Curve) (I : Frame) : Passage :=
  ⟨univ,fun t => if t < 0 then value A.start+t else if t ≤ 1 then value (A.run t)
    else value A.finish+(t-1 : ℝ), 0, I.modulus⟩

end Frame

/-- `Passage.translate`, unfolded. -/
def ptr (a : Passage) (i : ℤ) : Passage := {a with pos := deck i ∘ a.pos}

/-- `Passage.lower`, unfolded. -/
def plower (a b : Passage) : Prop :=
  a.below ⊆ b.below ∧ b.above ⊆ a.above ∧
    range a.pos ⊆ closure b.below ∧ range b.pos ⊆ closure a.above

/-- A set which contains every connected set of the complement of the line that it meets. -/
def Saturated (L T : Set ℂ) : Prop :=
  ∀ K, IsPreconnected K → K ⊆ Lᶜ → (K ∩ T).Nonempty → K ⊆ T

theorem saturated_upSet {f : ℝ → ℂ} : Saturated (range f) (upSet f) := by
  intro K hK hsub ⟨w, hwK, hw⟩ z hz
  refine hw.mono fun y hy => ?_
  have e1 := connectedComponentIn_eq (hK.subset_connectedComponentIn hwK hsub hz)
  rw [connectedComponentIn_eq hy, e1]
  exact mem_connectedComponentIn (hsub hz)

theorem saturated_downSet {f : ℝ → ℂ} : Saturated (range f) (downSet f) := by
  intro K hK hsub ⟨w, hwK, hw⟩ z hz
  refine hw.mono fun y hy => ?_
  have e1 := connectedComponentIn_eq (hK.subset_connectedComponentIn hwK hsub hz)
  rw [connectedComponentIn_eq hy, e1]
  exact mem_connectedComponentIn (hsub hz)

/-- A path from the base of the strip which leaves to `+ i∞` inside the strip: no point to the
right of the strip is in the closure of the upper side of a set containing it and the left ray. -/
theorem not_mem_closure_above {h m t₀ : ℝ} {u : ℝ → ℂ} (ht₀ : 0 < t₀)
    (hu : ContinuousOn u (Ico 0 t₀)) (hi : InjOn u (Ico 0 t₀)) (h0 : u 0 = (h : ℂ) * I)
    (hre : ∀ t ∈ Ico (0 : ℝ) t₀, (u t).re ∈ Icc 0 m)
    (hlim : Tendsto (fun t => (u t).im) (𝓝[<] t₀) atTop) {A : Set ℂ}
    (hray : ∀ s ≤ (0 : ℝ), (h : ℂ) * I + s ∈ A) (hA : u '' Ico 0 t₀ ⊆ A) {w : ℂ} (hw : m < w.re) :
    w ∉ closure {z : ℂ | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn Aᶜ (y * I)} := by
  set L : Set ℂ := (fun s : ℝ => (h : ℂ) * I + s) '' Iic 0 ∪ u '' Ico 0 t₀ with hL
  have hLA : L ⊆ A := union_subset (image_subset_iff.2 fun s hs => hray s hs) hA
  have i0 : (0 : ℝ) ∈ Ico 0 t₀ := ⟨le_rfl, ht₀⟩
  have hm : 0 ≤ m := by
    have := hre 0 i0
    rw [h0] at this
    simpa using this.2
  -- the image of `[0, t₀)` is closed
  have hLc : IsClosed L := by
    refine IsClosed.union ?_ ?_
    · have : (fun s : ℝ => (h : ℂ) * I + s) '' Iic 0 = {z : ℂ | z.im = h ∧ z.re ≤ 0} := by
        ext z
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨by simp, by simpa using hs⟩
        · rintro ⟨h1, h2⟩
          exact ⟨z.re, h2, Complex.ext (by simp) (by simp [h1])⟩
      rw [this]
      exact (isClosed_eq continuous_im continuous_const).inter
        (isClosed_le continuous_re continuous_const)
    · refine isClosed_of_closure_subset fun z hz => ?_
      have hev : ∀ᶠ t in 𝓝[<] t₀, |z.im| + 1 < (u t).im := hlim.eventually_gt_atTop _
      obtain ⟨t₁, ht₁, H⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht₀).1 hev
      set t₂ := max t₁ 0 with ht₂
      have ht₂' : t₂ < t₀ := max_lt ht₁ ht₀
      have hK : IsCompact (u '' Icc 0 t₂) :=
        isCompact_Icc.image_of_continuousOn (hu.mono (Icc_subset_Ico_right ht₂'))
      have hsub : u '' Ico 0 t₀ ∩ {z' : ℂ | z'.im < |z.im| + 1} ⊆ u '' Icc 0 t₂ := by
        rintro _ ⟨⟨t, ht, rfl⟩, him⟩
        refine ⟨t, ⟨ht.1, not_lt.1 fun c => ?_⟩, rfl⟩
        have : |z.im| + 1 < (u t).im := H ⟨(le_max_left _ _).trans_lt c, ht.2⟩
        exact lt_irrefl _ (this.trans him)
      have hzn : z ∈ {z' : ℂ | z'.im < |z.im| + 1} := by
        show z.im < |z.im| + 1
        linarith [le_abs_self z.im]
      have : z ∈ closure (u '' Ico 0 t₀ ∩ {z' : ℂ | z'.im < |z.im| + 1}) := by
        rw [inter_comm]
        exact (isOpen_lt continuous_im continuous_const).inter_closure ⟨hzn, hz⟩
      have := closure_mono hsub this
      rw [hK.isClosed.closure_eq] at this
      exact image_mono (Icc_subset_Ico_right ht₂') this
  intro hcl
  obtain ⟨w', hw'm, hw'⟩ := mem_closure_iff.1 hcl {z : ℂ | m < z.re}
    (isOpen_lt continuous_const continuous_re) hw
  obtain ⟨y, hy, hyh⟩ := (hw'.and (eventually_gt_atTop (max h 0))).exists
  have hyh' : h < y := (le_max_left _ _).trans_lt hyh
  have hy0 : 0 < y := (le_max_right _ _).trans_lt hyh
  -- a path from `w'` to `y i` off `L`
  have hyA : (y : ℂ) * I ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨w', hy⟩
  have hyL : (y : ℂ) * I ∈ Lᶜ := compl_subset_compl.2 hLA hyA
  have hw'L : w' ∈ connectedComponentIn Lᶜ ((y : ℂ) * I) :=
    connectedComponentIn_mono _ (compl_subset_compl.2 hLA) hy
  have hpc : IsPathConnected (connectedComponentIn Lᶜ ((y : ℂ) * I)) :=
    (hLc.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hyL)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn w' hw'L _ (mem_connectedComponentIn hyL)
  set K : Set ℂ := range γ with hKd
  have hKc : IsCompact K := isCompact_range γ.continuous
  have hKL : K ⊆ Lᶜ := by
    rintro _ ⟨s, rfl⟩
    exact connectedComponentIn_subset _ _ (hγ s)
  have hw'K : w' ∈ K := ⟨0, γ.source⟩
  have hyK : (y : ℂ) * I ∈ K := ⟨1, γ.target⟩
  obtain ⟨M, hM⟩ := (hKc.image continuous_im.norm).bddAbove
  have hMK : ∀ z ∈ K, |z.im| ≤ M := fun z hz => hM ⟨z, hz, rfl⟩
  set H := max (max M y) (max h |w'.im|) + 1 with hH
  have hHM : M < H := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hHy : y < H := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hHh : h < H := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_one _)
  have hHw : |w'.im| < H :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _)
  -- the first time at height `H`
  obtain ⟨s, hs, hsH⟩ : ∃ s ∈ Ico (0 : ℝ) t₀, H ≤ (u s).im := by
    have h1 : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico (0 : ℝ) t₀ := by
      refine mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds ht₀)) fun t ht => ?_
      exact ⟨le_of_lt ht.2, ht.1⟩
    obtain ⟨t, h2, h3⟩ := ((hlim.eventually_ge_atTop H).and h1).exists
    exact ⟨t, h3, h2⟩
  have hsI : Icc 0 s ⊆ Ico 0 t₀ := Icc_subset_Ico_right hs.2
  set S := Icc 0 s ∩ (fun t => (u t).im) ⁻¹' Ici H with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((continuous_im.comp_continuousOn (hu.mono hsI)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici) inter_subset_left
  obtain ⟨t₁, ht₁, hmin⟩ := hSc.exists_isLeast ⟨s, ⟨hs.1, le_rfl⟩, hsH⟩
  have ht₁0 : 0 ≤ t₁ := ht₁.1.1
  have ht₁I : Icc 0 t₁ ⊆ Ico 0 t₀ := (Icc_subset_Icc le_rfl ht₁.1.2).trans hsI
  have hu0 : (u 0).im = h := by rw [h0]; simp
  have before : ∀ t ∈ Ico 0 t₁, (u t).im < H := fun t ht => not_le.1 fun c =>
    ht.2.not_ge (hmin ⟨⟨ht.1, ht.2.le.trans ht₁.1.2⟩, c⟩)
  have at₁ : (u t₁).im = H := by
    refine le_antisymm (not_lt.1 fun c => ?_) ht₁.2
    obtain ⟨t, ht, e⟩ := intermediate_value_Ico ht₁0
      (continuous_im.comp_continuousOn (hu.mono ht₁I))
      (show H ∈ Ico ((u 0).im) ((u t₁).im) from ⟨by rw [hu0]; exact hHh.le, c⟩)
    exact (before t ht).ne e
  -- the proper line which turns right at height `H`
  set f : ℝ → ℂ := fun t =>
    u (max 0 (min t₁ t)) + ((min t 0 + max (t - t₁) 0 : ℝ) : ℂ) with hf
  have fl : ∀ t ≤ (0 : ℝ), f t = (h : ℂ) * I + t := by
    intro t ht
    simp only [hf]
    rw [min_eq_right (ht.trans ht₁0), max_eq_left ht, min_eq_left ht,
      max_eq_right (by linarith), add_zero, h0]
  have fm : ∀ t ∈ Icc 0 t₁, f t = u t := by
    intro t ht
    simp only [hf]
    rw [min_eq_right ht.2, max_eq_right ht.1, min_eq_right ht.1,
      max_eq_right (by linarith [ht.2] : t - t₁ ≤ 0), add_zero, ofReal_zero, add_zero]
  have fr : ∀ t, t₁ ≤ t → f t = u t₁ + ((t - t₁ : ℝ) : ℂ) := by
    intro t ht
    simp only [hf]
    rw [min_eq_left ht, max_eq_right ht₁0, min_eq_right (ht₁0.trans ht),
      max_eq_left (by linarith : (0 : ℝ) ≤ t - t₁), zero_add]
  have re_l : ∀ t ≤ (0 : ℝ), (f t).re = t := fun t ht => by rw [fl t ht]; simp
  have re_r : ∀ t, t₁ ≤ t → (f t).re = (u t₁).re + (t - t₁) := fun t ht => by
    rw [fr t ht, add_re, ofReal_re]
  have it₁ : t₁ ∈ Icc 0 t₁ := right_mem_Icc.2 ht₁0
  have hfP : ProperLine f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hu.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun t => ht₁I ⟨le_max_left _ _, max_le ht₁0 (min_le_left _ _)⟩).add ?_
      exact continuous_ofReal.comp ((continuous_id.min continuous_const).add
        ((continuous_id.sub continuous_const).max continuous_const))
    · have key : ∀ a b, a ≤ b → f a = f b → a = b := by
        intro a b hab e
        have er := congrArg Complex.re e
        have ei := congrArg Complex.im e
        rcases le_or_gt b 0 with b0 | b0
        · rwa [re_l a (hab.trans b0), re_l b b0] at er
        rcases le_or_gt t₁ a with a1 | a1
        · rw [re_r a a1, re_r b (a1.trans hab)] at er
          linarith
        rcases le_or_gt a 0 with a0 | a0
        · rw [re_l a a0] at er
          rw [fl a a0] at ei
          simp at ei
          rcases le_or_gt b t₁ with b1 | b1
          · have hbI : b ∈ Icc 0 t₁ := ⟨b0.le, b1⟩
            rw [fm b hbI] at er ei e
            have a00 : a = 0 := le_antisymm a0 (er ▸ (hre b (ht₁I hbI)).1)
            rw [a00] at e
            rw [fm 0 (left_mem_Icc.2 ht₁0)] at e
            exact absurd (hi i0 (ht₁I hbI) e) b0.ne
          · rw [fr b b1.le, add_im, ofReal_im, add_zero, at₁] at ei
            exact absurd ei hHh.ne
        have haI : a ∈ Icc 0 t₁ := ⟨a0.le, a1.le⟩
        rcases le_or_gt b t₁ with b1 | b1
        · have hbI : b ∈ Icc 0 t₁ := ⟨b0.le, b1⟩
          rw [fm a haI, fm b hbI] at e
          exact hi (ht₁I haI) (ht₁I hbI) e
        · have ei := congrArg Complex.im ((fm a haI).symm.trans (e.trans (fr b b1.le)))
          rw [add_im, ofReal_im, add_zero, at₁] at ei
          exact absurd ei (before a ⟨a0.le, a1⟩).ne
      intro a b e
      rcases le_total a b with c | c
      · exact key a b c e
      · exact (key b a c e.symm).symm
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      exact (re_l t ht).symm
    · have : Tendsto (fun t : ℝ => (u t₁).re + (t - t₁)) atTop atTop :=
        tendsto_atTop_add_const_left _ _
          (tendsto_atTop_add_const_right _ (-t₁) tendsto_id)
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop t₁] with t ht
      exact (re_r t ht).symm
  have hrange : ∀ z ∈ range f, z ∈ L ∨ (z.im = H ∧ (u t₁).re ≤ z.re) := by
    rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with t0 | t0
    · exact Or.inl (Or.inl ⟨t, t0, (fl t t0).symm⟩)
    rcases le_or_gt t t₁ with t1 | t1
    · exact Or.inl (Or.inr ⟨t, ht₁I ⟨t0.le, t1⟩, (fm t ⟨t0.le, t1⟩).symm⟩)
    · refine Or.inr ⟨by rw [fr t t1.le, add_im, ofReal_im, add_zero, at₁], ?_⟩
      rw [re_r t t1.le]
      linarith
  have hKf : K ⊆ (range f)ᶜ := by
    intro z hz hzf
    rcases hrange z hzf with h1 | ⟨h1, -⟩
    · exact hKL hz h1
    · have := (le_abs_self z.im).trans (hMK z hz)
      linarith
  have re1 := (hre t₁ (ht₁I it₁))
  have hdown : w' ∈ downSet f := by
    refine hfP.mem_downSet_of_ray fun t ht hmem => ?_
    have r1 : (w' - (t : ℂ) * I).re = w'.re := by simp
    have i1 : (w' - (t : ℂ) * I).im = w'.im - t := by simp
    have hr : m < w'.re := hw'm
    rcases hrange _ hmem with (⟨s', hs', e⟩ | ⟨s', hs', e⟩) | ⟨h1, -⟩
    · have er := congrArg Complex.re e
      rw [r1] at er
      simp at er
      linarith [show s' ≤ 0 from hs']
    · have := (hre s' hs').2
      rw [e, r1] at this
      linarith
    · rw [i1] at h1
      linarith [le_abs_self w'.im]
  have hup : (y : ℂ) * I ∈ upSet f := by
    set z' : ℂ := (y : ℂ) * I - 1 with hz'
    have hz'u : z' ∈ upSet f := by
      refine hfP.mem_upSet_of_ray fun t ht hmem => ?_
      have r1 : (z' + (t : ℂ) * I).re = -1 := by simp [hz']
      have i1 : (z' + (t : ℂ) * I).im = y + t := by simp [hz']
      rcases hrange _ hmem with (⟨s', hs', e⟩ | ⟨s', hs', e⟩) | ⟨-, h2⟩
      · have ei := congrArg Complex.im e
        rw [i1] at ei
        simp at ei
        linarith
      · have := (hre s' hs').1
        rw [e, r1] at this
        linarith
      · rw [r1] at h2
        linarith [re1.1]
    refine saturated_upSet (segment ℝ z' ((y : ℂ) * I)) (convex_segment _ _).isPreconnected ?_
      ⟨z', left_mem_segment _ _ _, hz'u⟩ (right_mem_segment _ _ _)
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ hmem
    have zr : (a • z' + b • ((y : ℂ) * I)).re = -a := by simp [hz']
    have zi : (a • z' + b • ((y : ℂ) * I)).im = y := by
      simp [hz']
      rw [← add_mul, hab, one_mul]
    rcases hrange _ hmem with (⟨s', hs', e⟩ | ⟨s', hs', e⟩) | ⟨h1, -⟩
    · have ei := congrArg Complex.im e
      rw [zi] at ei
      simp at ei
      linarith
    · have hr := (hre s' hs').1
      rw [e, zr] at hr
      have a0 : a = 0 := by linarith
      have b1 : b = 1 := by linarith
      rw [a0, b1, zero_smul, zero_add, one_smul] at e
      exact hyL (Or.inr ⟨s', hs', e⟩)
    · rw [zi] at h1
      linarith
  have := saturated_downSet K (isPreconnected_range γ.continuous) hKf ⟨w', hw'K, hdown⟩ hyK
  exact Set.disjoint_left.1 hfP.sides.2.2.1 hup this

/-- The same for a path which leaves to `- i∞` and the lower side. -/
theorem not_mem_closure_below {h m t₀ : ℝ} {u : ℝ → ℂ} (ht₀ : 0 < t₀)
    (hu : ContinuousOn u (Ico 0 t₀)) (hi : InjOn u (Ico 0 t₀)) (h0 : u 0 = (h : ℂ) * I)
    (hre : ∀ t ∈ Ico (0 : ℝ) t₀, (u t).re ∈ Icc 0 m)
    (hlim : Tendsto (fun t => (u t).im) (𝓝[<] t₀) atBot) {A : Set ℂ}
    (hray : ∀ s ≤ (0 : ℝ), (h : ℂ) * I + s ∈ A) (hA : u '' Ico 0 t₀ ⊆ A) {w : ℂ} (hw : m < w.re) :
    w ∉ closure {z : ℂ | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn Aᶜ (y * I)} := by
  intro hcl
  set c : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph with hc
  have cv : ∀ z, c z = (starRingEnd ℂ) z := fun z => rfl
  have cc : ∀ z, c (c z) = z := fun z => Complex.conj_conj z
  refine not_mem_closure_above (h := -h) (m := m) (u := fun t => c (u t)) (A := c '' A)
    (w := c w) ht₀ (c.continuous.comp_continuousOn hu) (c.injective.comp_injOn hi) ?_ ?_ ?_ ?_ ?_
    (by simpa [cv] using hw) ?_
  · rw [h0, cv]
    simp
  · intro t ht
    simpa [cv] using hre t ht
  · refine (tendsto_neg_atBot_atTop.comp hlim).congr fun t => ?_
    simp [cv]
  · intro s hs
    refine ⟨_, hray s hs, ?_⟩
    simp [cv]
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hA ⟨t, ht, rfl⟩, rfl⟩
  · have key : ∀ z, (∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn Aᶜ (y * I)) →
        ∀ᶠ y : ℝ in atTop, c z ∈ connectedComponentIn (c '' A)ᶜ (y * I) := by
      intro z hz
      filter_upwards [tendsto_neg_atTop_atBot.eventually hz] with y hy
      have hne : ((-y : ℝ) : ℂ) * I ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
      have e : c (((-y : ℝ) : ℂ) * I) = (y : ℂ) * I := by
        rw [cv]
        simp
      have := c.image_connectedComponentIn hne
      rw [e, c.image_compl] at this
      rw [← this]
      exact ⟨z, hy, rfl⟩
    exact map_mem_closure c.continuous hcl fun z hz => key z hz

/-- A crossing path through infinity has one side with no far right points. -/
theorem escape {m h : ℝ} {X : Curve} (hX : X.Simple) (hs : X.start = pt ((h : ℂ) * I))
    (htr : X.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})) (hp : pole ∈ X.trace) {A : Set ℂ}
    (hray : ∀ s ≤ (0 : ℝ), (h : ℂ) * I + s ∈ A)
    (hA : ∀ t ∈ unitInterval, value (X.run t) ∈ A) :
    (∀ w : ℂ, m < w.re →
        w ∉ closure {z : ℂ | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn Aᶜ (y * I)}) ∨
      (∀ w : ℂ, m < w.re →
        w ∉ closure {z : ℂ | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn Aᶜ (y * I)}) := by
  have hc : Continuous X.run := N17_2Window.continuous_run X
  have hs' : X.run 0 = pt ((h : ℂ) * I) := hs
  -- the first time at `pole`
  set S := unitInterval ∩ X.run ⁻¹' {pole} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨t₀, ht₀, hmin⟩ := hSc.exists_isLeast (by
    obtain ⟨t, ht, e⟩ := hp
    exact ⟨t, ht, e⟩)
  have ht₀p : X.run t₀ = pole := ht₀.2
  have h0p : X.run 0 ≠ pole := by rw [hs']; exact OnePoint.coe_ne_infty _
  have ht₀0 : 0 < t₀ := lt_of_le_of_ne ht₀.1.1 fun e => h0p (e ▸ ht₀p)
  have hI : Ico 0 t₀ ⊆ unitInterval := fun t ht => ⟨ht.1, ht.2.le.trans ht₀.1.2⟩
  have hfin : ∀ t ∈ Ico (0 : ℝ) t₀, X.run t = pt (value (X.run t)) := by
    intro t ht
    have : X.run t ≠ pole := fun c => ht.2.not_ge (hmin ⟨hI ht, c⟩)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 this
    rw [← hz]
    rfl
  set u : ℝ → ℂ := fun t => value (X.run t) with hu
  have huc : ContinuousOn u (Ico 0 t₀) := by
    intro t ht
    have hv : ContinuousAt value (X.run t) := by
      rw [hfin t ht]
      exact OnePoint.continuousAt_coe.2 (continuousAt_id.congr (Eventually.of_forall fun _ => rfl))
    exact (hv.comp hc.continuousAt).continuousWithinAt
  have hui : InjOn u (Ico 0 t₀) := by
    intro a ha b hb e
    refine hX (hI ha) (hI hb) ?_
    rw [hfin a ha, hfin b hb]
    exact congrArg pt e
  have hu0 : u 0 = (h : ℂ) * I := by
    show value (X.run 0) = _
    rw [hs']
    rfl
  have hre : ∀ t ∈ Ico (0 : ℝ) t₀, (u t).re ∈ Icc 0 m := by
    intro t ht
    have h1 : pt (u t) ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := by
      rw [← hfin t ht]
      exact htr ⟨t, hI ht, rfl⟩
    have h2 : u t ∈ closure {z : ℂ | z.re ∈ Ioo 0 m} := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
      exact h1
    exact closure_minimal (t := {z : ℂ | z.re ∈ Icc 0 m})
      (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage continuous_re) h2
  -- the height tends to infinity
  have hbig : ∀ R : ℝ, ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico (0 : ℝ) t₀ ∧ R < |(u t).im| := by
    intro R
    have hK : IsCompact (closedBall (0 : ℂ) (R + m)) := isCompact_closedBall _ _
    have hnb : (pt '' closedBall (0 : ℂ) (R + m))ᶜ ∈ 𝓝 (X.run t₀) := by
      rw [ht₀p]
      refine (hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨z, -, e⟩
      exact OnePoint.coe_ne_infty z e
    have h1 : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ico (0 : ℝ) t₀ := by
      refine mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds ht₀0)) fun t ht => ?_
      exact ⟨le_of_lt ht.2, ht.1⟩
    filter_upwards [h1, nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds hnb)] with t ht h2
    refine ⟨ht, not_le.1 fun c => h2 ⟨u t, ?_, (hfin t ht).symm⟩⟩
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have := hre t ht
    rw [abs_of_nonneg this.1]
    linarith [this.2]
  obtain ⟨t₁, ht₁, H⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht₀0).1 (hbig 1)
  have hK : Ioo (max t₁ 0) t₀ ⊆ Ico 0 t₀ := fun t ht =>
    ⟨((le_max_right _ _).trans_lt ht.1).le, ht.2⟩
  have hJ : ∀ t ∈ Ioo (max t₁ 0) t₀, 1 < |(u t).im| := fun t ht =>
    (H ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩).2
  have hmax : max t₁ 0 < t₀ := max_lt ht₁ ht₀0
  have hev : ∀ᶠ t in 𝓝[<] t₀, t ∈ Ioo (max t₁ 0) t₀ := Ioo_mem_nhdsLT hmax
  have hsign : (∀ t ∈ Ioo (max t₁ 0) t₀, 0 < (u t).im) ∨
      (∀ t ∈ Ioo (max t₁ 0) t₀, (u t).im < 0) := by
    by_contra hc'
    rw [not_or] at hc'
    push Not at hc'
    obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hc'
    have h0mem : (0 : ℝ) ∈ (fun t => (u t).im) '' Ioo (max t₁ 0) t₀ :=
      (isPreconnected_Ioo.image _ (continuous_im.comp_continuousOn
        (huc.mono hK))).Icc_subset ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨ha', hb'⟩
    obtain ⟨t, ht, e⟩ := h0mem
    have e' : (u t).im = 0 := e
    have := hJ t ht
    rw [e', abs_zero] at this
    linarith
  have hAu : u '' Ico 0 t₀ ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact hA t (hI ht)
  have habs : Tendsto (fun t => |(u t).im|) (𝓝[<] t₀) atTop :=
    tendsto_atTop.2 fun R => (hbig R).mono fun t ht => ht.2.le
  rcases hsign with hpos | hneg
  · refine Or.inl fun w hw => not_mem_closure_above ht₀0 huc hui hu0 hre ?_ hray hAu hw
    refine habs.congr' ?_
    filter_upwards [hev] with t ht
    exact abs_of_pos (hpos t ht)
  · refine Or.inr fun w hw => not_mem_closure_below ht₀0 huc hui hu0 hre ?_ hray hAu hw
    refine tendsto_neg_atTop_iff.1 (habs.congr' ?_)
    filter_upwards [hev] with t ht
    exact abs_of_neg (hneg t ht)

/-- A crossing pair with the two `lower` clauses does not pass through infinity. -/
theorem no_pole (I : Frame) (X Y : Curve)
    (hX : X.Simple ∧ X.start = I.start false ∧ X.finish ∈ I.oneEdge ∧ X.trace ⊆ closure I.strip)
    (hY : Y.Simple ∧ Y.start = I.start true ∧ Y.finish ∈ I.oneEdge ∧ Y.trace ⊆ closure I.strip)
    (hl : ∀ j : ℤ, let C := ptr (I.extendedLine X) j
      let D := ptr (I.extendedLine Y) j
      plower C D ∧ plower D (ptr (I.extendedLine X) (j + 1))) :
    pole ∉ X.trace ∧ pole ∉ Y.trace := by
  set a := I.extendedLine X with ha
  set b := I.extendedLine Y with hb
  -- far right points of every translate
  have far : ∀ (Z : Curve), Z.finish ∈ I.oneEdge → ∀ j : ℤ,
      ∃ w ∈ range (ptr (I.extendedLine Z) j).pos, I.modulus < w.re := by
    intro Z hZ j
    obtain ⟨z, hz, e⟩ := hZ
    refine ⟨_, ⟨2, rfl⟩, ?_⟩
    have h2 : (I.extendedLine Z).pos 2 = value Z.finish + ((2 - 1 : ℝ) : ℂ) := by
      show (if (2 : ℝ) < 0 then _ else if (2 : ℝ) ≤ 1 then _ else _) = _
      rw [if_neg (by norm_num), if_neg (by norm_num)]
    have hv : value Z.finish = z := by rw [← e]; rfl
    show I.modulus < (deck j ((I.extendedLine Z).pos 2)).re
    have hzr : z.re = I.modulus := hz
    rw [h2, hv]
    simp [deck, hzr]
  have mem : ∀ (Z : Curve), ∀ t ∈ unitInterval, value (Z.run t) ∈ range (I.extendedLine Z).pos := by
    intro Z t ht
    refine ⟨t, ?_⟩
    show (if t < 0 then _ else if t ≤ 1 then _ else _) = _
    rw [if_neg ht.1.not_gt, if_pos ht.2]
  have ray : ∀ (Z : Curve) (h : ℝ), Z.start = pt ((h : ℂ) * Complex.I) →
      ∀ s ≤ (0 : ℝ), (h : ℂ) * Complex.I + s ∈ range (I.extendedLine Z).pos := by
    intro Z h hZ s hs
    have hv : value Z.start = (h : ℂ) * Complex.I := by rw [hZ]; rfl
    rcases hs.eq_or_lt with h0 | h0
    · have : value (Z.run 0) = (h : ℂ) * Complex.I := hv
      rw [h0, ofReal_zero, add_zero, ← this]
      exact mem Z 0 ⟨le_rfl, zero_le_one⟩
    · refine ⟨s, ?_⟩
      show (if s < 0 then _ else if s ≤ 1 then _ else _) = _
      rw [if_pos h0, hv]
  have z0 : ∀ c : Passage, (ptr c 0).pos = c.pos := by
    intro c
    funext t
    show deck 0 (c.pos t) = c.pos t
    simp [deck]
  have above0 : ∀ c : Passage, (ptr c 0).above =
      {z : ℂ | ∀ᶠ y : ℝ in atTop, z ∈ connectedComponentIn (range c.pos)ᶜ (y * Complex.I)} := by
    intro c
    show {z : ℂ | ∀ᶠ y : ℝ in atTop,
      z ∈ connectedComponentIn (range (ptr c 0).pos)ᶜ (y * Complex.I)} = _
    rw [z0]
  have below0 : ∀ c : Passage, (ptr c 0).below =
      {z : ℂ | ∀ᶠ y : ℝ in atBot, z ∈ connectedComponentIn (range c.pos)ᶜ (y * Complex.I)} := by
    intro c
    show {z : ℂ | ∀ᶠ y : ℝ in atBot,
      z ∈ connectedComponentIn (range (ptr c 0).pos)ᶜ (y * Complex.I)} = _
    rw [z0]
  constructor
  · intro hp
    rcases escape (m := I.modulus) (h := I.driver) (A := range a.pos) hX.1 hX.2.1 hX.2.2.2 hp
      (ray X _ hX.2.1) (mem X) with H | H
    · obtain ⟨w, hw, hwm⟩ := far Y hY.2.2.1 0
      have := (hl 0).1.2.2.2 hw
      rw [above0] at this
      exact H w hwm this
    · obtain ⟨w, hw, hwm⟩ := far Y hY.2.2.1 (-1)
      have l := (hl (-1)).2
      rw [show (-1 : ℤ) + 1 = 0 from rfl] at l
      have := l.2.2.1 hw
      rw [below0] at this
      exact H w hwm this
  · intro hp
    rcases escape (m := I.modulus) (h := I.force) (A := range b.pos) hY.1 hY.2.1 hY.2.2.2 hp
      (ray Y _ hY.2.1) (mem Y) with H | H
    · obtain ⟨w, hw, hwm⟩ := far X hX.2.2.1 (0 + 1)
      have := (hl 0).2.2.2.2 hw
      rw [above0] at this
      exact H w hwm this
    · obtain ⟨w, hw, hwm⟩ := far X hX.2.2.1 0
      have := (hl 0).1.2.2.1 hw
      rw [below0] at this
      exact H w hwm this


theorem pos_eq (F : Frame) (X : Curve) : (F.extendedLine X).pos = extPath (uc X) := by
  funext t
  show (if t < 0 then value X.start+t else if t ≤ 1 then value (X.run t)
    else value X.finish+((t-1 : ℝ) : ℂ)) = extPath (uc X) t
  split_ifs with h0 h1
  · rw [extPath_left _ h0.le]
    rfl
  · rw [extPath_mid _ ⟨not_lt.1 h0, h1⟩]
    rfl
  · rw [extPath_right _ (not_le.1 h1).le]
    first
      | rfl
      | (push_cast; rfl)
      | simp [uc, Curve.finish]


/-! ### Curves built from pieces -/


theorem finish_ofFun' {f : ℝ → Sph} (hf : ContinuousOn f unitInterval) :
    (Curve.ofFun f).finish = f 1 := by
  show (Curve.ofRaw _).finish = f 1
  rw [IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  exact IGBlueprint.Lib.N1_2.ofFun_spec hf 1


theorem mulI_cont : Continuous (atInfinity (fun z : ℂ => z * Complex.I)) :=
  (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous

theorem deck_cont (k : ℤ) : Continuous (atInfinity (deck k)) :=
  (Homeomorph.addRight ((fullTurn : ℂ) * k * Complex.I)).onePointCongr.continuous

/-- The segment of the imaginary axis from height `x` to height `y`. -/
def base_seg (x y : ℝ) : Curve := (linePiece x y).map (atInfinity (fun z => z * Complex.I))

theorem line_cont (x y : ℝ) : Continuous fun t : ℝ => realPt (x + t * (y - x)) :=
  OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))

theorem base_seg_finish (x y : ℝ) : (base_seg x y).finish = pt ((y : ℂ) * Complex.I) := by
  have h : (linePiece x y).finish = realPt y := by
    show (Curve.ofFun _).finish = _
    rw [finish_ofFun' (line_cont x y).continuousOn]
    congr 1
    ring
  unfold base_seg
  rw [finish_map _ mulI_cont, h]
  rfl

theorem base_seg_mem {x y : ℝ} {w : Sph} (hw : w ∈ (base_seg x y).trace) :
    ∃ t ∈ uIcc x y, w = pt ((t : ℂ) * Complex.I) := by
  have h : (linePiece x y).trace = (fun t : ℝ => realPt (x + t * (y - x))) '' unitInterval :=
    IGBlueprint.Lib.N30_2Trace.trace_ofFun (line_cont x y).continuousOn
  unfold base_seg at hw
  rw [IGBlueprint.Lib.N30_2Trace.trace_map _ mulI_cont, h] at hw
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hw
  refine ⟨x + t * (y - x), ?_, rfl⟩
  rcases le_total x y with c | c
  · rw [uIcc_of_le c]
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  · rw [uIcc_of_ge c]
    exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩

theorem join_sub (a b : Curve) (h : a.finish = b.start) : (a.join b).trace ⊆ a.trace ∪ b.trace := by
  have c : Continuous fun t : ℝ => if t ≤ 1/2 then a.run (2*t) else b.run (2*t-1) := by
    refine Continuous.if_le ((IGBlueprint.Lib.N17_2Window.continuous_run a).comp (by fun_prop))
      ((IGBlueprint.Lib.N17_2Window.continuous_run b).comp (by fun_prop)) continuous_id
      continuous_const fun t ht => ?_
    have e1 : (2 : ℝ) * t = 1 := by rw [ht]; norm_num
    have e0 : (2 : ℝ) * t - 1 = 0 := by rw [e1]; norm_num
    rw [e0, e1]
    exact h
  unfold Curve.join
  rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun c.continuousOn]
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  split_ifs with h1
  · exact Or.inl ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
  · exact Or.inr ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩

theorem between_spec (c : Curve) {x y : Sph} (hx : x ∈ c.trace) (hy : y ∈ c.trace) :
    (c.between x y).trace ⊆ c.trace ∧ (c.between x y).start = x := by
  have fx := IGBlueprint.Lib.N17_2Step.firstTime_spec hx
  have fy := IGBlueprint.Lib.N17_2Step.firstTime_spec hy
  constructor
  · unfold Curve.between Curve.part
    have cont : Continuous fun s : ℝ =>
        c.run (c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * s) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun cont.continuousOn]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [hs.1, hs.2, fx.1.1, fy.1.1]
    · nlinarith [hs.1, hs.2, fx.1.2, fy.1.2]
  · unfold Curve.between
    rw [IGBlueprint.Lib.N1_1J.part_start]
    exact fx.2

theorem trace_closed (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)).isClosed

/-! ### The two sides of the moving line -/

theorem base_down {m H : ℝ} {u : ℝ → ℂ} (hm : 0 < m) (C : Cross m H u) {y : ℝ} (hy : y ≤ H) :
    (y : ℂ) * Complex.I ∈ closure (downSet (extPath u)) := by
  have hf := C.properLine hm
  rcases hy.eq_or_lt with e | lt
  · refine (hf.subset_closure_sides ⟨0, ?_⟩).2
    rw [extPath_left u le_rfl, C.zero, e]
    simp
  · have t : Tendsto (fun ε : ℝ => (y : ℂ) * Complex.I - (ε : ℂ)) (𝓝[>] 0)
        (𝓝 ((y : ℂ) * Complex.I)) := by
      have c : Continuous fun ε : ℝ => (y : ℂ) * Complex.I - (ε : ℂ) := by fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine mem_closure_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine hf.mem_downSet_of_ray fun τ hτ ⟨s, hs⟩ => ?_
    have re : (extPath u s).re = -ε := by rw [hs]; simp
    have s0 : s < 0 := by
      by_contra h
      rw [not_lt] at h
      rcases le_total s 1 with s1 | s1
      · rw [extPath_mid u ⟨h, s1⟩] at re
        linarith [(C.re s ⟨h, s1⟩).1]
      · rw [C.re_right s1] at re
        linarith
    have im := congrArg Complex.im hs
    rw [extPath_left u s0.le, C.zero] at im
    simp at im
    linarith

theorem base_up {m H : ℝ} {u : ℝ → ℂ} (hm : 0 < m) (C : Cross m H u) {y : ℝ} (hy : H ≤ y) :
    (y : ℂ) * Complex.I ∈ closure (upSet (extPath u)) := by
  have hf := C.properLine hm
  rcases hy.eq_or_lt with e | lt
  · refine (hf.subset_closure_sides ⟨0, ?_⟩).1
    rw [extPath_left u le_rfl, C.zero, e]
    simp
  · have t : Tendsto (fun ε : ℝ => (y : ℂ) * Complex.I - (ε : ℂ)) (𝓝[>] 0)
        (𝓝 ((y : ℂ) * Complex.I)) := by
      have c : Continuous fun ε : ℝ => (y : ℂ) * Complex.I - (ε : ℂ) := by fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine mem_closure_of_tendsto t ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine hf.mem_upSet_of_ray fun τ hτ ⟨s, hs⟩ => ?_
    have re : (extPath u s).re = -ε := by rw [hs]; simp
    have s0 : s < 0 := by
      by_contra h
      rw [not_lt] at h
      rcases le_total s 1 with s1 | s1
      · rw [extPath_mid u ⟨h, s1⟩] at re
        linarith [(C.re s ⟨h, s1⟩).1]
      · rw [C.re_right s1] at re
        linarith
    have im := congrArg Complex.im hs
    rw [extPath_left u s0.le, C.zero] at im
    simp at im
    linarith

/-- A finite point of the set `S` in the closed strip which meets the far edge at `e` only. -/
def Good (m : ℝ) (S : Set ℂ) (e : ℂ) (w : Sph) : Prop :=
  ∃ z ∈ S, w = pt z ∧ z.re ∈ Icc 0 m ∧ (z.re = m → z = e)

theorem good_seg {m x y : ℝ} {S : Set ℂ} {e : ℂ} {w : Sph} (hm : 0 < m)
    (side : ∀ t ∈ uIcc x y, (t : ℂ) * Complex.I ∈ S) (hw : w ∈ (base_seg x y).trace) :
    Good m S e w := by
  obtain ⟨t, ht, rfl⟩ := base_seg_mem hw
  have re : ((t : ℂ) * Complex.I).re = 0 := by simp
  refine ⟨_, side t ht, rfl, ?_, fun h => ?_⟩
  · rw [re]
    exact ⟨le_rfl, hm.le⟩
  · rw [re] at h
    exact absurd h hm.ne

theorem lift_trace {A : Curve} (hp : pole ∉ A.trace) (k : ℤ) :
    (A.map (atInfinity (deck k))).trace = pt '' ((fun t => deck k (uc A t)) '' Icc 0 1) := by
  rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (deck_cont k), image_image]
  show atInfinity (deck k) '' (A.run '' Icc 0 1) = _
  rw [image_image]
  refine image_congr fun t ht => ?_
  rw [run_eq_pt hp ht]
  rfl

theorem trace_zero {A : Curve} (hp : pole ∉ A.trace) :
    A.trace = pt '' ((fun t => deck 0 (uc A t)) '' Icc 0 1) := by
  rw [image_image]
  show A.run '' Icc 0 1 = _
  refine image_congr fun t ht => ?_
  rw [run_eq_pt hp ht]
  simp [deck]

theorem good_arc {m H : ℝ} {A : Curve} (hp : pole ∉ A.trace) (C : Cross m H (uc A))
    (first : A.firstTime (pt '' {z : ℂ | z.re = m}) = 1) (k : ℤ) {S : Set ℂ} {w : Sph}
    (side : range (fun t => deck k (extPath (uc A) t)) ⊆ S)
    (hw : w ∈ pt '' ((fun t => deck k (uc A t)) '' Icc 0 1)) :
    Good m S (deck k (uc A 1)) w := by
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hw
  have re : (deck k (uc A t)).re = (uc A t).re := by simp [deck]
  refine ⟨_, side ⟨t, ?_⟩, rfl, ?_, fun h => ?_⟩
  · show deck k (extPath (uc A) t) = deck k (uc A t)
    rw [extPath_mid _ ht]
  · rw [re]
    exact C.re t ht
  · rw [re] at h
    have le : A.firstTime (pt '' {z : ℂ | z.re = m}) ≤ t := by
      unfold Curve.firstTime
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, uc A t, h, (run_eq_pt hp ht).symm⟩)
      rintro s (rfl | hs)
      · exact zero_le_one
      · exact hs.1.1
    rw [first] at le
    rw [le_antisymm ht.2 le]

theorem meet {m H : ℝ} (hm : 0 < m) {X : Curve} (hp : pole ∉ X.trace) (C : Cross m H (uc X))
    {e1 e2 : ℂ} (ne : e1 ≠ e2) {w : Sph}
    (h1 : Good m (closure (downSet (extPath (uc X)))) e1 w)
    (h2 : Good m (closure (upSet (extPath (uc X)))) e2 w) :
    w ∈ X.trace ∧ w ∉ pt '' {z : ℂ | z.re = m} := by
  obtain ⟨z, hz1, rfl, re, far1⟩ := h1
  obtain ⟨z', hz2, e, -, far2⟩ := h2
  obtain rfl : z = z' := OnePoint.coe_injective e
  have hf := C.properLine hm
  obtain ⟨s, hs⟩ := hf.closure_inter ⟨hz2, hz1⟩
  have nm : z.re ≠ m := fun h => ne ((far1 h).symm.trans (far2 h))
  refine ⟨?_, fun ⟨a, ha, ea⟩ => nm ?_⟩
  · have s0 : 0 ≤ s := by
      by_contra h
      rw [not_le] at h
      have := C.re_left h.le
      rw [hs] at this
      linarith [re.1]
    have s1 : s ≤ 1 := by
      by_contra h
      rw [not_le] at h
      have := C.re_right h.le
      rw [hs] at this
      linarith [re.2]
    refine ⟨s, ⟨s0, s1⟩, ?_⟩
    rw [run_eq_pt hp ⟨s0, s1⟩, ← extPath_mid (uc X) ⟨s0, s1⟩, hs]
  · have : a = z := OnePoint.coe_injective ea
    rw [← this]
    exact ha

theorem below_zero (c : Passage) : (ptr c 0).below = downSet c.pos := by
  have h : (ptr c 0).pos = c.pos := by
    funext t
    show deck 0 (c.pos t) = c.pos t
    simp [deck]
  show {z : ℂ | ∀ᶠ y : ℝ in atBot,
    z ∈ connectedComponentIn (range (ptr c 0).pos)ᶜ (y * Complex.I)} = _
  rw [h]
  rfl

theorem above_zero (c : Passage) : (ptr c 0).above = upSet c.pos := by
  have h : (ptr c 0).pos = c.pos := by
    funext t
    show deck 0 (c.pos t) = c.pos t
    simp [deck]
  show {z : ℂ | ∀ᶠ y : ℝ in atTop,
    z ∈ connectedComponentIn (range (ptr c 0).pos)ᶜ (y * Complex.I)} = _
  rw [h]
  rfl

/-- Planar. Every moving path passes the entrance of a chamber that reaches the far edge, strictly before that edge. -/
theorem through (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A B : Curve) (s : Bool)
    (hB : I.ordered (if s then (A, B) else (B, A))) (q : Sph)
    (key0 : q ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace) : q ∈ B.trace ∧ q ∉ I.oneEdge := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  let F : Frame := ⟨I.modulus, I.driver, I.force⟩
  have turn : fullTurn ≠ 0 := by
    unfold fullTurn
    positivity
  cases s
  · change I.ordered (B, A) at hB
    have hQ := hB.1 false
    have hP := hB.1 true
    have hl : ∀ j : ℤ, plower (ptr (F.extendedLine B) j) (ptr (F.extendedLine A) j) ∧
        plower (ptr (F.extendedLine A) j) (ptr (F.extendedLine B) (j + 1)) :=
      fun j => ⟨(hB.2.2 j).1, (hB.2.2 j).2.1⟩
    obtain ⟨pX, pA⟩ := no_pole F B A ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩
      ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩ hl
    have CX : Cross I.modulus I.driver (uc B) :=
      cross_uc hm hQ.1 pX hQ.2.1 hQ.2.2.1 hQ.2.2.2.1
    have CA : Cross I.modulus I.force (uc A) :=
      cross_uc hm hP.1 pA hP.2.1 hP.2.2.1 hP.2.2.2.1
    have first : A.firstTime (pt '' {z : ℂ | z.re = I.modulus}) = 1 := hP.2.2.2.2.1
    have Astart : A.start = pt ((I.force : ℂ) * Complex.I) := hP.2.1
    have low : range (fun t => deck (-1) (extPath (uc A) t)) ⊆
        closure (downSet (extPath (uc B))) := by
      have h := (hl (-1)).2.2.2.1
      rw [show (-1 : ℤ) + 1 = 0 by norm_num, below_zero, pos_eq] at h
      have e' : (ptr (F.extendedLine A) (-1)).pos = fun t => deck (-1) (extPath (uc A) t) := by
        funext t
        show deck (-1) ((F.extendedLine A).pos t) = _
        rw [pos_eq]
      rwa [e'] at h
    have high : range (fun t => deck 0 (extPath (uc A) t)) ⊆
        closure (upSet (extPath (uc B))) := by
      have h := (hl 0).1.2.2.2
      rw [above_zero, pos_eq] at h
      have e' : (ptr (F.extendedLine A) 0).pos = fun t => deck 0 (extPath (uc A) t) := by
        funext t
        show deck 0 ((F.extendedLine A).pos t) = _
        rw [pos_eq]
      rwa [e'] at h
    set u := I.nearestBase A .right with hu
    set v := I.nearestBase A .left with hv
    set Am := A.map (atInfinity (deck (-1))) with hAm
    have contI : Continuous fun y : ℝ => pt ((y : ℂ) * Complex.I) :=
      OnePoint.continuous_coe.comp (by fun_prop)
    have Amstart : Am.start = pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) := by
      rw [hAm, start_map _ (deck_cont _), Astart]
      show pt (deck (-1) ((I.force : ℂ) * Complex.I)) = _
      congr 1
      simp only [deck]
      push_cast
      ring
    have umem : u ∈ {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ Am.trace} := by
      have h : u = sSup {y ∈ Icc (I.force - fullTurn) I.driver | pt (y * Complex.I) ∈ Am.trace} := by
        rw [hu]
        exact if_pos rfl
      rw [h]
      refine IsClosed.csSup_mem (isClosed_Icc.inter ((trace_closed Am).preimage contI)) ?_
        ⟨I.driver, fun y hy => hy.1.2⟩
      refine ⟨I.force - fullTurn, ⟨le_rfl, by linarith [sep.2]⟩, ?_⟩
      rw [← Amstart]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have vmem : v ∈ {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
      have h : v = sInf {y ∈ Icc I.driver I.force | pt (y * Complex.I) ∈ A.trace} := by
        rw [hv]
        exact if_neg (by decide)
      rw [h]
      refine IsClosed.csInf_mem (isClosed_Icc.inter ((trace_closed A).preimage contI)) ?_
        ⟨I.driver, fun y hy => hy.1.1⟩
      refine ⟨I.force, ⟨by linarith [sep.1], le_rfl⟩, ?_⟩
      rw [← Astart]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have finA : A.finish ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have finAm : Am.finish ∈ Am.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have b1 := between_spec Am umem.2 finAm
    have b2 := between_spec A vmem.2 finA
    have key : q ∈
        ((base_seg I.driver u).join (Am.between (pt (u * Complex.I)) Am.finish)).trace ∩
        ((base_seg I.driver v).join (A.between (pt (v * Complex.I)) A.finish)).trace :=
      key0
    have g1 : Good I.modulus (closure (downSet (extPath (uc B)))) (deck (-1) (uc A 1)) q := by
      rcases join_sub _ _ (by rw [base_seg_finish, b1.2]) key.1 with h | h
      · refine good_seg hm (fun t ht => base_down hm CX ?_) h
        rw [uIcc_of_ge umem.1.2] at ht
        exact ht.2
      · refine good_arc pA CA first (-1) low ?_
        rw [← lift_trace pA]
        exact b1.1 h
    have g2 : Good I.modulus (closure (upSet (extPath (uc B)))) (deck 0 (uc A 1)) q := by
      rcases join_sub _ _ (by rw [base_seg_finish, b2.2]) key.2 with h | h
      · refine good_seg hm (fun t ht => base_up hm CX ?_) h
        rw [uIcc_of_le vmem.1.1] at ht
        exact ht.1
      · refine good_arc pA CA first 0 high ?_
        rw [← trace_zero pA]
        exact b2.1 h
    refine meet hm pX CX (fun h => turn ?_) g1 g2
    have := congrArg Complex.im h
    simp [deck] at this
    linarith
  · change I.ordered (A, B) at hB
    have hP := hB.1 false
    have hQ := hB.1 true
    have hl : ∀ j : ℤ, plower (ptr (F.extendedLine A) j) (ptr (F.extendedLine B) j) ∧
        plower (ptr (F.extendedLine B) j) (ptr (F.extendedLine A) (j + 1)) :=
      fun j => ⟨(hB.2.2 j).1, (hB.2.2 j).2.1⟩
    obtain ⟨pA, pX⟩ := no_pole F A B ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
      ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1⟩ hl
    have CX : Cross I.modulus I.force (uc B) :=
      cross_uc hm hQ.1 pX hQ.2.1 hQ.2.2.1 hQ.2.2.2.1
    have CA : Cross I.modulus I.driver (uc A) :=
      cross_uc hm hP.1 pA hP.2.1 hP.2.2.1 hP.2.2.2.1
    have first : A.firstTime (pt '' {z : ℂ | z.re = I.modulus}) = 1 := hP.2.2.2.2.1
    have Astart : A.start = pt ((I.driver : ℂ) * Complex.I) := hP.2.1
    have low : range (fun t => deck 0 (extPath (uc A) t)) ⊆
        closure (downSet (extPath (uc B))) := by
      have h := (hl 0).1.2.2.1
      rw [below_zero, pos_eq] at h
      have e' : (ptr (F.extendedLine A) 0).pos = fun t => deck 0 (extPath (uc A) t) := by
        funext t
        show deck 0 ((F.extendedLine A).pos t) = _
        rw [pos_eq]
      rwa [e'] at h
    have high : range (fun t => deck 1 (extPath (uc A) t)) ⊆
        closure (upSet (extPath (uc B))) := by
      have h := (hl 0).2.2.2.2
      rw [show (0 : ℤ) + 1 = 1 by norm_num, above_zero, pos_eq] at h
      have e' : (ptr (F.extendedLine A) 1).pos = fun t => deck 1 (extPath (uc A) t) := by
        funext t
        show deck 1 ((F.extendedLine A).pos t) = _
        rw [pos_eq]
      rwa [e'] at h
    have key : q ∈
        ((base_seg I.force I.driver).join A).trace ∩
        ((base_seg I.force (I.driver + fullTurn)).join (A.map (atInfinity (deck 1)))).trace :=
      key0
    have j1 : (base_seg I.force I.driver).finish = A.start := by
      rw [base_seg_finish, Astart]
    have j2 : (base_seg I.force (I.driver + fullTurn)).finish =
        (A.map (atInfinity (deck 1))).start := by
      rw [base_seg_finish, start_map _ (deck_cont _), Astart]
      show _ = pt (deck 1 ((I.driver : ℂ) * Complex.I))
      congr 1
      simp only [deck]
      push_cast
      ring
    have g1 : Good I.modulus (closure (downSet (extPath (uc B)))) (deck 0 (uc A 1)) q := by
      rcases join_sub _ _ j1 key.1 with h | h
      · refine good_seg hm (fun t ht => base_down hm CX ?_) h
        rw [uIcc_of_ge (by linarith [sep.1] : I.driver ≤ I.force)] at ht
        exact ht.2
      · refine good_arc pA CA first 0 low ?_
        rw [← trace_zero pA]
        exact h
    have g2 : Good I.modulus (closure (upSet (extPath (uc B)))) (deck 1 (uc A 1)) q := by
      rcases join_sub _ _ j2 key.2 with h | h
      · refine good_seg hm (fun t ht => base_up hm CX ?_) h
        rw [uIcc_of_le (by linarith [sep.2] : I.force ≤ I.driver + fullTurn)] at ht
        exact ht.1
      · refine good_arc pA CA first 1 high ?_
        rw [← lift_trace pA]
        exact h
    refine meet hm pX CX (fun h => turn ?_) g1 g2
    have := congrArg Complex.im h
    simp [deck] at this
    linarith

end

end IGBlueprint.Piece
end Piece

namespace IGBlueprint.E3.ThroughMap

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N11_1FinFin (upTo upTo_one upTo_clock clock_exists prefix_iff map_path map_upTo)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

local notation "𝕀" => Icc (0 : ℝ) 1

theorem map_run {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : c.map F = Curve.ofFun (F ∘ c.run) := by
  conv_lhs => rw [← IGBlueprint.Lib.N62_7Fin.ofFun_run c]
  exact map_path (N1_2.continuousOn_run c) hF

theorem map_trace {X : Curve} {f : SphereMap} (hf : ContinuousOn f X.trace) : (X.map f).trace = f '' X.trace := by
  have h1 : ContinuousOn (f ∘ X.run) unitInterval := hf.comp (N17_2Window.continuous_run X).continuousOn fun s hs => ⟨s, hs, rfl⟩
  have h2 : (X.map f).trace = (Curve.ofFun (f ∘ X.run)).trace := rfl
  rw [h2, N5_2.trace_ofFun h1, image_comp]; rfl

/-- The clock of an image path. -/
theorem map_clock {c : Curve} {F : SphereMap} (hF : ContinuousOn F c.trace) : ∃ φ : ℝ → ℝ, MonotoneOn φ 𝕀 ∧
    MapsTo φ 𝕀 𝕀 ∧ φ 1 = 1 ∧ (∀ t ∈ 𝕀, ∃ s ∈ 𝕀, φ s = t) ∧ (∀ s ∈ 𝕀, (c.map F).run (φ s) = F (c.run s)) ∧
      ∀ x ∈ 𝕀, (c.part 0 x).map F = (c.map F).part 0 (φ x) := by
  have hc := N1_2.continuousOn_run c
  have hFc : ContinuousOn (F ∘ c.run) 𝕀 := hF.comp hc (mapsTo_image _ _)
  obtain ⟨φ, h1, h2, h3, h4, h5, h5', h6⟩ := clock_exists hFc
  rw [← map_run hF] at h6
  refine ⟨φ, h1, h3, h5, h5', h6, fun x hx => ?_⟩
  have hs : Icc 0 x ⊆ 𝕀 := Icc_subset_Icc_right hx.2
  have e1 : c.part 0 x = upTo c.run x := N5_2.ofFun_congr fun s _ => by simp
  have e2 : (c.map F).part 0 (φ x) = upTo (c.map F).run (φ x) := N5_2.ofFun_congr fun s _ => by simp
  rw [e1, e2, map_upTo hx.1 (hc.mono hs) (hF.mono (image_mono hs))]
  exact upTo_clock hx.1 h4 rfl (h1.mono hs) (h2.mono hs)
    ((N1_2.continuousOn_run _).mono (Icc_subset_Icc_right (h3 hx).2)) fun s hs' => (h6 s (hs hs')).symm

variable {K E V V' : Set Sph} {F : SphereMap} {c : Curve}

theorem not_before {c : Curve} {V : Set Sph} {u : ℝ} (hu : u ∈ 𝕀) (h : u < c.firstTime V) : c.run u ∉ V :=
  fun h1 => absurd (N15_3G1Cut.firstTime_le hu h1) (not_le.2 h)

/-- **The first visit read through a map.** -/
theorem through_map (hF : ContinuousOn F K) (hc : c.trace ⊆ K) (hV : IsClosed V) (hV' : IsClosed V')
    (hm : ∀ x ∈ E, x ∈ V ↔ F x ∈ V') (h : (c.through V).trace ⊆ E) :
    (c.map F).through V' = (c.through V).map F := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := map_clock (hF.mono hc)
  have hT := N15_3G1Cut.firstTime_mem c V
  set T := c.firstTime V with hTd
  have hin : ∀ s ∈ Icc 0 T, c.run s ∈ E := fun s hs => h (by rw [N6_3Fin.trace_through]; exact ⟨s, hs, rfl⟩)
  have hb : ∀ u ∈ 𝕀, u < φ T → (c.map F).run u ∉ V' := fun u hu hut => by
    obtain ⟨s, hs, rfl⟩ := h4 u hu
    have hst : s < T := lt_of_not_ge fun h7 => absurd (h1 hT hs h7) (not_le.2 hut)
    rw [h5 s hs, ← hm _ (hin s ⟨hs.1, hst.le⟩)]
    exact not_before hs hst
  have key : (c.map F).firstTime V' = φ T := by
    by_cases hd : Disjoint c.trace V
    · have hT1 : T = 1 := N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace c u) hu
      rw [hT1, h3]
      refine N2_9.firstTime_eq_one fun u hu => ?_
      obtain ⟨s, hs, e⟩ := h4 u u.2
      have e1 : (c.map F).rep u = F (c.run s) := by rw [← h5 s hs, e, ← N1_2.run_eq_rep]
      rw [e1, ← hm _ (hin s ⟨hs.1, by rw [hT1]; exact hs.2⟩)] at hu
      exact disjoint_left.1 hd ⟨s, hs, rfl⟩ hu
    · have h7 : c.run T ∈ V := N4_6ClosedHit.first_hits hV hd
      refine le_antisymm (N15_3G1Cut.firstTime_le (h2 hT) ?_) ?_
      · rw [h5 T hT]; exact (hm _ (hin T ⟨hT.1, le_rfl⟩)).1 h7
      · exact le_firstTime' hV' (h2 hT).2 hb
  show (c.map F).part 0 ((c.map F).firstTime V') = (c.part 0 T).map F
  rw [key, h6 T hT]
where
  le_firstTime' {c : Curve} {V' : Set Sph} {t : ℝ} (hV' : IsClosed V') (ht : t ≤ 1)
      (h : ∀ u ∈ 𝕀, u < t → c.run u ∉ V') : t ≤ c.firstTime V' := by
    by_contra h1
    have h2 := N15_3G1Cut.firstTime_mem c V'
    refine h _ h2 (not_le.1 h1) (N4_6ClosedHit.first_hits hV' fun hd => ?_)
    have h3 : c.firstTime V' = 1 := N2_9.firstTime_eq_one fun u hu => disjoint_left.1 hd (N17_2Chart.rep_mem_trace c u) hu
    exact h1 (by rw [h3]; exact ht)

end IGBlueprint.E3.ThroughMap

namespace IGBlueprint.Piece.ChamberTime
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric Function IGBlueprint IGBlueprint.Piece
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Cell loop lineArc pk Gap)
open IGBlueprint.Piece.N77_4 (Cross extPath extPath_mid uc)
open IGBlueprint.Piece.N78_LastChamber
open InteractingSLE.WangWu (jordanIn)
open scoped Real Classical

theorem chamber_lines (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (o : I.ordered (if s then (A, X) else (X, A))) (D : Chamber) (hD : D ∈ I.disks A s)
    (ne : Disjoint (closure D.U) I.oneEdge ∨ D.enter ≠ I.start s) :
    ∃ (F : ℝ) (b c : ℝ → ℂ) (h0 h1 : ℝ), ∃ (_ : Path I.modulus F h0 b) (_ : Path I.modulus F h1 c),
      (∃ σ, Held I.modulus σ X) ∧
      range (IGBlueprint.Piece.N77_4.extPath b) ⊆ closure (downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) ∧
      range (IGBlueprint.Piece.N77_4.extPath c) ⊆ closure (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) ∧
      (I.pieces A s).1.trace = pt '' (b '' Icc 0 1) ∧
      (I.pieces A s).2.trace = pt '' (c '' Icc 0 1) ∧
      (I.pieces A s).1.start = pt ((F : ℂ) * Complex.I) ∧
      pt ⁻¹' D.U ⊆ upSet (IGBlueprint.Piece.N77_4.extPath b) ∧ pt ⁻¹' D.U ⊆ downSet (IGBlueprint.Piece.N77_4.extPath c) ∧
      IsPreconnected (pt ⁻¹' D.U) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have sep : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  have turn : fullTurn = 2 * Real.pi := rfl
  have s1 := sep.1
  have s2 := sep.2
  rw [turn] at s2
  obtain ⟨comp, ⟨f, ch⟩, gap, ent, lv⟩ : IsComp (I.strip \ ((I.pieces A s).1.trace ∪
      (I.pieces A s).2.trace)) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A s ∧
      D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
      (D.leave ∈ I.oneEdge ∨ D.leave ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
        (I.pieces A s).1.firstTime {D.enter} < (I.pieces A s).1.firstTime {D.leave}) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2⟩
  have enter_near : D.enter ∈ closure D.U := (N78_LastChamber.disk_model ch).2
  have leave_near : D.leave ∈ closure D.U := by
    obtain ⟨⟨⟨⟨hu, fc⟩, -, fy⟩, -⟩⟩ := And.intro ch trivial
    have pm : (pole : Sph) ∈ closure half := IGBlueprint.Lib.N1_1.pole_mem_closure_half
    rw [← hu.2.2.1.image_eq, ← fy]
    exact fc.image_closure (mem_image_of_mem f pm)
  have eoff : D.enter ∉ I.oneEdge :=
    (IGBlueprint.PassesProof.passes_at I hI hs A X s o D.enter ent).2
  have eX := (IGBlueprint.PassesProof.passes_at I hI hs A X s o D.enter ent).1
  have poles : pole ∉ (if s then (A, X) else (X, A)).1.trace ∧
      pole ∉ (if s then (A, X) else (X, A)).2.trace :=
    IGBlueprint.Piece.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
      ⟨(o.1 false).1, (o.1 false).2.1, (o.1 false).2.2.1, (o.1 false).2.2.2.1⟩
      ⟨(o.1 true).1, (o.1 true).2.1, (o.1 true).2.2.1, (o.1 true).2.2.2.1⟩
      (fun j => ⟨(o.2.2 j).1, (o.2.2 j).2.1⟩)
  have held : ∀ (Y : Curve) (q : Bool),
      (Y = if q then (if s then (A, X) else (X, A)).2 else (if s then (A, X) else (X, A)).1) →
      pole ∉ Y.trace → Held I.modulus (if q then I.force else I.driver) Y := by
    intro Y q hY hp
    have p := o.1 q
    rw [← hY] at p
    obtain ⟨q1, q2, q3, q4, q5, -⟩ := p
    exact ⟨q1, q2, q3, q4, q5, hp⟩
  have pos : ∀ (Y : Curve) (j : ℤ),
      ((I.extendedLine Y).translate j).pos = IGBlueprint.Piece.N77_4.extPath (lifted Y j) := by
    intro Y j
    have e : (I.extendedLine Y).pos = IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc Y) :=
      IGBlueprint.Piece.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck j ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Piece.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  -- the chamber in the plane
  set V : Set ℂ := pt ⁻¹' D.U with hV
  obtain ⟨z0, z0m, Ucomp⟩ := comp
  have Usub : D.U ⊆ I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) := by
    rw [Ucomp]
    exact connectedComponentIn_subset _ _
  have Urange : (D.U : Set Sph) ⊆ range pt := fun z hz => by
    obtain ⟨w, -, e⟩ := (Usub hz).1
    exact ⟨w, e⟩
  have ptinj : Function.Injective pt := OnePoint.coe_injective
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have pcont : Continuous pt := OnePoint.continuous_coe
  have UV : pt '' V = D.U := image_preimage_eq_of_subset Urange
  have Vc : IsPreconnected V := by
    have : IsPreconnected (D.U : Set Sph) := by
      rw [Ucomp]
      exact isPreconnected_connectedComponentIn
    exact this.preimage_of_isOpenMap ptinj popen Urange
  have Vn : V.Nonempty := by
    have : z0 ∈ (D.U : Set Sph) := by
      rw [Ucomp]
      exact mem_connectedComponentIn z0m
    obtain ⟨w, e⟩ := Urange this
    exact ⟨w, show pt w ∈ D.U from e ▸ this⟩
  have Vstrip : V ⊆ {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
    intro w hw
    obtain ⟨w', h, e⟩ := (Usub hw).1
    rwa [ptinj e] at h
  have Vcl : ∀ w : ℂ, pt w ∈ closure D.U → w ∈ closure V := fun w hw => by
    rw [hV, ← popen.preimage_closure_eq_closure_preimage pcont]
    exact hw
  have gapV : ∀ {G : Set ℂ}, D.U ⊆ pt '' G → V ⊆ G := fun {G} h w hw => by
    obtain ⟨w', h', e⟩ := h hw
    rwa [ptinj e] at h'
  -- the two boundary arcs, and the chamber between them
  obtain ⟨F, b, c, h0, h1, Pb, Pc, hX, hb, hc, eB, eC, st, lower, upper⟩ :
      ∃ (F : ℝ) (b c : ℝ → ℂ) (h0 h1 : ℝ), ∃ (Pb : Path I.modulus F h0 b)
        (Pc : Path I.modulus F h1 c), (∃ σ, Held I.modulus σ X) ∧
        range (IGBlueprint.Piece.N77_4.extPath b) ⊆ closure (downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) ∧
        range (IGBlueprint.Piece.N77_4.extPath c) ⊆ closure (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) ∧
        (I.pieces A s).1.trace = pt '' (b '' Icc 0 1) ∧
        (I.pieces A s).2.trace = pt '' (c '' Icc 0 1) ∧
        (I.pieces A s).1.start = pt ((F : ℂ) * Complex.I) ∧
        V ⊆ upSet (IGBlueprint.Piece.N77_4.extPath b) ∧ V ⊆ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
    cases s
    · have hX : Held I.modulus I.driver X := held X false rfl poles.1
      have hA : Held I.modulus I.force A := held A true rfl poles.2
      have off0 : pt ((I.driver : ℂ) * Complex.I) ∉ A.openTrace := by
        have q := (o.1 true).2.2.2.2.2 0 false
        have e : pt (deck 0 (value (I.start false))) = pt ((I.driver : ℂ) * Complex.I) := by
          show pt (deck 0 ((I.driver : ℂ) * Complex.I)) = _
          simp [deck]
        rwa [e] at q
      have off1 : pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) ∉ A.openTrace := by
        have q := (o.1 true).2.2.2.2.2 1 false
        have e : pt (deck 1 (value (I.start false))) =
            pt (((I.driver + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
          show pt (deck 1 ((I.driver : ℂ) * Complex.I)) = _
          congr 1
          simp only [deck, fullTurn]
          push_cast
          ring
        rwa [e] at q
      have low : range (IGBlueprint.Piece.N77_4.extPath (lifted A (-1))) ⊆ closure (downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) := by
        have q := (o.2.2 (-1)).2.1.2.2.1
        change range ((I.extendedLine A).translate (-1)).pos ⊆
          closure (downSet ((I.extendedLine X).translate (-1 + 1)).pos) at q
        rw [pos, pos, show (-1 + 1 : ℤ) = 0 by ring, lifted_zero X] at q
        exact q
      have high : range (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) ⊆ closure (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) := by
        have q := (o.2.2 0).1.2.2.2
        change range ((I.extendedLine A).translate 0).pos ⊆
          closure (upSet ((I.extendedLine X).translate 0).pos) at q
        rw [pos, pos, lifted_zero, lifted_zero] at q
        exact q
      obtain ⟨b, c, h1, Pb, Pc, P0, P1, hb, hc, tB, tC, ⟨yb, ybI, τ, τI, eτ, ib⟩,
          ⟨yc, ycI, σ, σI, eσ, ic⟩⟩ := legs_first hm sep hX hA off0 off1 low high
      have eB : (I.pieces A false).1.trace = pt '' (b '' Icc 0 1) := tB
      have eC : (I.pieces A false).2.trace = pt '' (c '' Icc 0 1) := tC
      have g : D.U ⊆ pt '' (upSet (IGBlueprint.Piece.N77_4.extPath (lifted A (-1))) ∩ downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A))) := by
        have eg : I.gap A false =
            upSet ((I.extendedLine A).translate (-1)).pos ∩
              downSet ((I.extendedLine A).translate 0).pos := by
          have z : (I.extendedLine A).translate 0 = I.extendedLine A := by
            show ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage) = _
            have : deck 0 = id := by funext w; simp [deck]
            rw [this]
            rfl
          rw [z]
          rfl
        rwa [eg, pos, pos, lifted_zero] at gap
      have Vg := gapV g
      -- a contact away from the start of the partner
      obtain ⟨z, zX, zoff, zne, zB, zV⟩ : ∃ z : Sph, z ∈ X.trace ∧ z ∉ I.oneEdge ∧ z ≠ X.start ∧
          z ∈ (I.pieces A false).1.trace ∩ (I.pieces A false).2.trace ∧ z ∈ closure D.U := by
        by_cases h : D.enter = X.start
        · have dis : Disjoint (closure D.U) I.oneEdge :=
            ne.resolve_right fun k => k (h.trans hX.start)
          obtain ⟨lp, lt0⟩ := lv.resolve_left (fun k => Set.disjoint_left.1 dis leave_near k)
          obtain ⟨lX, loff⟩ := IGBlueprint.PassesProof.passes_at I hI hs A X false o D.leave lp
          refine ⟨D.leave, lX, loff, fun h' => ?_, lp, leave_near⟩
          rw [h.trans h'.symm] at lt0
          exact lt_irrefl _ lt0
        · exact ⟨D.enter, eX, eoff, h, ent, enter_near⟩
      rw [hX.trace] at zX
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := zX
      set w := IGBlueprint.Piece.N77_4.uc X t with hw
      have wre : w.re ∈ Icc 0 I.modulus := (hX.cross hm).re t ht
      have wm : w.re < I.modulus := lt_of_le_of_ne wre.2 fun e => zoff ⟨w, e, rfl⟩
      have wV : w ∈ closure V := Vcl w zV
      have wseg : ∀ y ∈ Icc (I.force - fullTurn) I.force, w ≠ (y : ℂ) * Complex.I := by
        intro y hy e
        have off : Disjoint (X.trace \ {X.start})
            (pt '' ((fun y : ℝ => (y : ℂ) * Complex.I) '' Icc (I.force - fullTurn) I.force)) :=
          o.2.1
        refine off.ne_of_mem (a := pt w) ⟨?_, zne⟩
          (b := pt w) ⟨w, ⟨y, hy, e.symm⟩, rfl⟩ rfl
        rw [hX.trace]
        exact ⟨w, ⟨t, ht, rfl⟩, rfl⟩
      have wdr : w ≠ (I.driver : ℂ) * Complex.I :=
        wseg _ ⟨by rw [turn]; linarith, by linarith⟩
      have mb : w ∈ b '' Icc 0 1 := by
        have := zB.1
        rw [eB] at this
        obtain ⟨w', h, e⟩ := this
        rwa [ptinj e] at h
      have mc : w ∈ c '' Icc 0 1 := by
        have := zB.2
        rw [eC] at this
        obtain ⟨w', h, e⟩ := this
        rwa [ptinj e] at h
      have end_of : ∀ (d x : ℝ → ℂ) (y τ' F' H' h' : ℝ), Path I.modulus F' h' d →
          Path I.modulus H' h' x → τ' ∈ Icc (0 : ℝ) 1 →
          d '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc F' y ∪ x '' Icc τ' 1 →
          d 1 = x 1 := by
        intro d x y τ' F' H' h' Pd Px hτ img
        have mem : d 1 ∈ d '' Icc 0 1 := mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
        rw [img] at mem
        rcases mem with ⟨q, -, e⟩ | ⟨q, hq, e⟩
        · have := congrArg Complex.re e
          rw [Pd.one] at this
          simp at this
          linarith
        · have qI : q ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hq.1, hq.2⟩
          have q1 : q = 1 := Px.far q qI (by rw [e]; exact Pd.one)
          rw [← e, q1]
      have Bl0 : Path I.modulus (I.force - 2 * Real.pi) (h1 - 2 * Real.pi) (lifted A (-1)) := P0
      have tb : b 1 = lifted A (-1) 1 := end_of b _ yb τ _ _ _ Pb Bl0 τI ib
      have tc : c 1 = IGBlueprint.Piece.N77_4.uc A 1 := end_of c _ yc σ _ _ _ Pc P1 σI ic
      have Lb := Pb.toCross.properLine hm
      have Lc := Pc.toCross.properLine hm
      have L0 := P0.toCross.properLine hm
      have L1 := P1.toCross.properLine hm
      have ybI' := ybI
      rw [turn] at ybI'
      have leb : Below (IGBlueprint.Piece.N77_4.extPath (lifted A (-1))) (IGBlueprint.Piece.N77_4.extPath b) := by
        refine below_of_up L0 Lb (leg_bound_up (y := yb) hm P0.toCross Pb (by linarith [Real.pi_pos])
          ybI'.1 (ib ▸ union_subset_union_right _ (image_mono (Icc_subset_Icc_left τI.1))) tb)
      have lec : Below (IGBlueprint.Piece.N77_4.extPath c) (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) := by
        refine below_of_down Lc L1 (leg_bound_down (y := yc) hm P1.toCross Pc (by linarith)
          ycI.2 (ic ▸ union_subset_union_right _ (image_mono (Icc_subset_Icc_left σI.1))) tc)
      have rext : ∀ (d : ℝ → ℂ) (q : ℂ), q ∈ d '' Icc 0 1 → q ∈ range (IGBlueprint.Piece.N77_4.extPath d) := by
        rintro d q ⟨r, hr, rfl⟩
        exact ⟨r, IGBlueprint.Piece.N77_4.extPath_mid _ hr⟩
      have free : ∀ v ∈ V, v ∉ range (IGBlueprint.Piece.N77_4.extPath b) ∧ v ∉ range (IGBlueprint.Piece.N77_4.extPath c) := by
        have one : ∀ (d : ℝ → ℂ) (F' h' : ℝ), Path I.modulus F' h' d →
            (∀ v ∈ V, v ∉ d '' Icc 0 1) → ∀ v ∈ V, v ∉ range (IGBlueprint.Piece.N77_4.extPath d) := by
          intro d F' h' Pd off v hv r
          have re := Vstrip hv
          rw [IGBlueprint.Piece.N77_4.mem_range_extPath] at r
          rcases r with ⟨q, hq, e⟩ | r | ⟨q, hq, e⟩
          · have := re.1
            rw [← e, Pd.zero] at this
            simp at this
            linarith
          · exact off v hv r
          · have := re.2
            rw [← e] at this
            simp [Pd.one] at this
            linarith
        intro v hv
        refine ⟨one b _ _ Pb (fun v hv h => ?_) v hv, one c _ _ Pc (fun v hv h => ?_) v hv⟩
        · exact (Usub hv).2 (Or.inl (by rw [eB]; exact mem_image_of_mem _ h))
        · exact (Usub hv).2 (Or.inr (by rw [eC]; exact mem_image_of_mem _ h))
      have nb : ∀ (x : ℝ → ℂ) (τ' H' h' y : ℝ), Path I.modulus H' h' x → τ' ∈ Icc (0 : ℝ) 1 →
          x τ' = (y : ℂ) * Complex.I → y ∈ Icc (I.force - fullTurn) I.force →
          H' ∈ Icc (I.force - fullTurn) I.force → uIcc I.driver y ⊆ Icc (I.force - fullTurn) I.force →
          ∀ (d : ℝ → ℂ) (h'' : ℝ), Path I.modulus I.driver h'' d → d 1 = x 1 →
          d '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver y ∪ x '' Icc τ' 1 →
          w ∈ d '' Icc 0 1 →
          w ∈ range (IGBlueprint.Piece.N77_4.extPath x) ∧
            ∀ᶠ q in 𝓝 w, (q ∈ range (IGBlueprint.Piece.N77_4.extPath x) ↔ q ∈ range (IGBlueprint.Piece.N77_4.extPath d)) := by
        intro x τ' H' h' y Px hτ ex hy hH seg d h'' Pd top img mw
        have mx : w ∈ x '' Icc τ' 1 := by
          rw [img] at mw
          rcases mw with ⟨q, hq, e⟩ | h
          · exact absurd e.symm (wseg q (seg hq))
          · exact h
        obtain ⟨q, hq, eq⟩ := mx
        have qI : q ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hq.1, hq.2⟩
        refine ⟨⟨q, by rw [IGBlueprint.Piece.N77_4.extPath_mid _ qI, eq]⟩, ?_⟩
        have early : w ∉ x '' Icc 0 τ' := by
          rintro ⟨r, hr, er⟩
          have rI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hτ.2⟩
          have rq : r = q := Px.inj rI qI (er.trans eq.symm)
          have qt : q = τ' := le_antisymm (rq ▸ hr.2) hq.1
          exact wseg y hy (by rw [← eq, qt, ex])
        have segw : w ∉ (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver y := by
          rintro ⟨r, hr, er⟩
          exact wseg r (seg hr) er.symm
        have ray : ∀ a ∈ Icc (I.force - fullTurn) I.force,
            w ∉ {z : ℂ | z.re ≤ 0 ∧ z.im = a} := by
          rintro a ha ⟨h1, h2⟩
          refine wseg a ha ?_
          apply Complex.ext
          · simp
            exact le_antisymm h1 wre.1
          · simp [h2]
        have rc : ∀ a : ℝ, IsClosed {z : ℂ | z.re ≤ 0 ∧ z.im = a} := fun a =>
          (isClosed_le Complex.continuous_re continuous_const).inter
            (isClosed_eq Complex.continuous_im continuous_const)
        have ec : IsClosed (x '' Icc 0 τ') :=
          (isCompact_Icc.image_of_continuousOn
            (Px.cont.mono (Icc_subset_Icc_right hτ.2))).isClosed
        have sc : IsClosed ((fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc I.driver y) :=
          (isCompact_uIcc.image (by fun_prop)).isClosed
        have dH : I.driver ∈ Icc (I.force - fullTurn) I.force :=
          ⟨by rw [turn]; linarith, by linarith⟩
        filter_upwards [ec.isOpen_compl.mem_nhds early, sc.isOpen_compl.mem_nhds segw,
          (rc H').isOpen_compl.mem_nhds (ray H' hH),
          (rc I.driver).isOpen_compl.mem_nhds (ray _ dH)] with p pe ps pH pd
        rw [IGBlueprint.Piece.N77_4.mem_range_extPath, IGBlueprint.Piece.N77_4.mem_range_extPath, img, top]
        constructor
        · rintro (⟨r, hr, e⟩ | ⟨r, hr, e⟩ | h)
          · exact absurd ⟨by rw [← e, Px.zero]; simpa using hr, by rw [← e, Px.zero]; simp⟩ pH
          · rcases le_total r τ' with c | c
            · exact absurd ⟨r, ⟨hr.1, c⟩, e⟩ pe
            · exact Or.inr (Or.inl (Or.inr ⟨r, ⟨c, hr.2⟩, e⟩))
          · exact Or.inr (Or.inr h)
        · rintro (⟨r, hr, e⟩ | (h | ⟨r, hr, e⟩) | h)
          · exact absurd ⟨by rw [← e, Pd.zero]; simpa using hr, by rw [← e, Pd.zero]; simp⟩ pd
          · exact absurd h ps
          · exact Or.inr (Or.inl ⟨r, ⟨hτ.1.trans hr.1, hr.2⟩, e⟩)
          · exact Or.inr (Or.inr h)
      have segb : uIcc I.driver yb ⊆ Icc (I.force - fullTurn) I.force := by
        rw [uIcc_of_ge ybI.2]
        exact Icc_subset_Icc ybI.1 (by linarith)
      have segc : uIcc I.driver yc ⊆ Icc (I.force - fullTurn) I.force := by
        rw [uIcc_of_le ycI.1]
        exact Icc_subset_Icc (by rw [turn]; linarith) ycI.2
      obtain ⟨wa, sameb⟩ := nb (lifted A (-1)) τ (I.force - 2 * Real.pi) _ yb Bl0 τI eτ
        ⟨ybI.1, by linarith [ybI.2]⟩ ⟨by rw [turn], by linarith [Real.pi_pos]⟩ segb b _ Pb tb ib mb
      obtain ⟨wa', samec⟩ := nb (IGBlueprint.Piece.N77_4.uc A) σ I.force _ yc P1 σI eσ
        ⟨(by rw [turn]; linarith [ycI.1] : I.force - fullTurn ≤ yc), ycI.2⟩
        ⟨by rw [turn]; linarith [Real.pi_pos], le_rfl⟩ segc c _ Pc tc ic mc
      have lower : V ⊆ upSet (IGBlueprint.Piece.N77_4.extPath b) := by
        have ev := no_between_near L0 Lb leb wa sameb
        obtain ⟨v, hv, hvV⟩ := mem_closure_iff_nhds.1 wV _ ev
        have vu : v ∈ upSet (IGBlueprint.Piece.N77_4.extPath b) := by
          have two : v ∈ upSet (IGBlueprint.Piece.N77_4.extPath b) ∪ downSet (IGBlueprint.Piece.N77_4.extPath b) := by
            rw [Lb.sides.2.2.2.1]; exact (free v hvV).1
          exact two.resolve_right (hv (Vg hvV).1)
        refine (side_of_preconnected Lb Vc fun v hv => (free v hv).1).resolve_right fun d => ?_
        exact Set.disjoint_left.1 Lb.sides.2.2.1 vu (d hvV)
      have upper : V ⊆ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
        have wc : w ∈ range (IGBlueprint.Piece.N77_4.extPath c) := rext c w mc
        have ev := no_between_near Lc L1 lec wc (samec.mono fun _ h => h.symm)
        obtain ⟨v, hv, hvV⟩ := mem_closure_iff_nhds.1 wV _ ev
        have vd : v ∈ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
          have two : v ∈ upSet (IGBlueprint.Piece.N77_4.extPath c) ∪ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
            rw [Lc.sides.2.2.2.1]; exact (free v hvV).2
          exact two.resolve_left fun u => hv u (Vg hvV).2
        refine (side_of_preconnected Lc Vc fun v hv => (free v hv).2).resolve_left fun u => ?_
        exact Set.disjoint_left.1 Lc.sides.2.2.1 (u hvV) vd
      exact ⟨_, b, c, _, _, Pb, Pc, ⟨_, hX⟩, hb, hc, eB, eC,
        leg_start _ _ _ (between_start (near_right sep hA)), lower, upper⟩
    · have hA : Held I.modulus I.driver A := held A false rfl poles.1
      have hX : Held I.modulus I.force X := held X true rfl poles.2
      have low : range (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) ⊆ closure (downSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) := by
        have q := (o.2.2 0).1.2.2.1
        change range ((I.extendedLine A).translate 0).pos ⊆
          closure (downSet ((I.extendedLine X).translate 0).pos) at q
        rw [pos, pos, lifted_zero, lifted_zero] at q
        exact q
      have high : range (IGBlueprint.Piece.N77_4.extPath (lifted A 1)) ⊆ closure (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc X))) := by
        have q := (o.2.2 0).2.1.2.2.2
        change range ((I.extendedLine A).translate (0 + 1)).pos ⊆
          closure (upSet ((I.extendedLine X).translate 0).pos) at q
        rw [pos, pos, show (0 + 1 : ℤ) = 1 by ring, lifted_zero X] at q
        exact q
      obtain ⟨b, c, h0, Pb, Pc, P0, P1, hb, hc, tB, tC, ib, ic⟩ :=
        legs_second hm sep hA hX o.2.1 low high
      have eB : (I.pieces A true).1.trace = pt '' (b '' Icc 0 1) := tB
      have eC : (I.pieces A true).2.trace = pt '' (c '' Icc 0 1) := tC
      have g : D.U ⊆ pt '' (upSet (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) ∩ downSet (IGBlueprint.Piece.N77_4.extPath (lifted A 1))) := by
        have eg : I.gap A true =
            upSet (I.extendedLine A).pos ∩ downSet ((I.extendedLine A).translate 1).pos := rfl
        have z : (I.extendedLine A).pos = IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A) :=
          IGBlueprint.Piece.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ A
        rwa [eg, pos, z] at gap
      have Vg := gapV g
      have end_of : ∀ (d x : ℝ → ℂ) (y F' H' h' : ℝ), Path I.modulus F' h' d →
          Path I.modulus H' h' x →
          d '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc F' y ∪ x '' Icc 0 1 →
          d 1 = x 1 := by
        intro d x y F' H' h' Pd Px img
        have mem : d 1 ∈ d '' Icc 0 1 := mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)
        rw [img] at mem
        rcases mem with ⟨q, -, e⟩ | ⟨q, hq, e⟩
        · have := congrArg Complex.re e
          rw [Pd.one] at this
          simp at this
          linarith
        · have q1 : q = 1 := Px.far q hq (by rw [e]; exact Pd.one)
          rw [← e, q1]
      have tb : b 1 = IGBlueprint.Piece.N77_4.uc A 1 := end_of b _ _ _ _ _ Pb P0 ib
      have tc : c 1 = lifted A 1 1 := end_of c _ _ _ _ _ Pc P1 ic
      have Lb := Pb.toCross.properLine hm
      have Lc := Pc.toCross.properLine hm
      have L0 := P0.toCross.properLine hm
      have L1 := P1.toCross.properLine hm
      have leb : Below (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc A)) (IGBlueprint.Piece.N77_4.extPath b) :=
        below_of_up L0 Lb (leg_bound_up (y := I.driver) hm P0.toCross Pb (by linarith) le_rfl
          ib.subset tb)
      have lec : Below (IGBlueprint.Piece.N77_4.extPath c) (IGBlueprint.Piece.N77_4.extPath (lifted A 1)) :=
        below_of_down Lc L1 (leg_bound_down (y := I.driver + 2 * Real.pi) hm P1.toCross Pc
          (by linarith) le_rfl ic.subset tc)
      -- right of the left edge each arc runs along its line
      have same : ∀ (d x : ℝ → ℂ) (y F' H' h' : ℝ), Path I.modulus F' h' d →
          Path I.modulus H' h' x →
          d '' Icc 0 1 = (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc F' y ∪ x '' Icc 0 1 →
          d 1 = x 1 → ∀ q : ℂ, 0 < q.re → (q ∈ range (IGBlueprint.Piece.N77_4.extPath x) ↔ q ∈ range (IGBlueprint.Piece.N77_4.extPath d)) := by
        intro d x y F' H' h' Pd Px img top q q0
        rw [IGBlueprint.Piece.N77_4.mem_range_extPath, IGBlueprint.Piece.N77_4.mem_range_extPath, img, top]
        constructor
        · rintro (⟨r, hr, e⟩ | h | h)
          · rw [← e, Px.zero] at q0
            simp at q0
            linarith
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr h)
        · rintro (⟨r, hr, e⟩ | (⟨r, -, e⟩ | h) | h)
          · rw [← e, Pd.zero] at q0
            simp at q0
            linarith
          · rw [← e] at q0
            simp at q0
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      have far : ∀ (d : ℝ → ℂ) (F' h' : ℝ), Path I.modulus F' h' d →
          ∃ q : ℂ, 0 < q.re ∧ q ∈ upSet (IGBlueprint.Piece.N77_4.extPath d) := by
        intro d F' h' Pd
        refine ⟨((I.modulus + 1 : ℝ) : ℂ) + ((h' + 1 : ℝ) : ℂ) * Complex.I, by simp; linarith, ?_⟩
        refine (Pd.toCross.properLine hm).mem_upSet_of_ray fun t ht r => ?_
        have := ((Pd.bank hm).far _ (by simp)).1 r
        simp at this
        linarith
      have free : ∀ v ∈ V, v ∉ range (IGBlueprint.Piece.N77_4.extPath b) ∧ v ∉ range (IGBlueprint.Piece.N77_4.extPath c) := by
        have one : ∀ (d : ℝ → ℂ) (F' h' : ℝ), Path I.modulus F' h' d →
            (∀ v ∈ V, v ∉ d '' Icc 0 1) → ∀ v ∈ V, v ∉ range (IGBlueprint.Piece.N77_4.extPath d) := by
          intro d F' h' Pd off v hv r
          have re := Vstrip hv
          rw [IGBlueprint.Piece.N77_4.mem_range_extPath] at r
          rcases r with ⟨q, hq, e⟩ | r | ⟨q, hq, e⟩
          · have := re.1
            rw [← e, Pd.zero] at this
            simp at this
            linarith
          · exact off v hv r
          · have := re.2
            rw [← e] at this
            simp [Pd.one] at this
            linarith
        intro v hv
        refine ⟨one b _ _ Pb (fun v hv h => ?_) v hv, one c _ _ Pc (fun v hv h => ?_) v hv⟩
        · exact (Usub hv).2 (Or.inl (by rw [eB]; exact mem_image_of_mem _ h))
        · exact (Usub hv).2 (Or.inr (by rw [eC]; exact mem_image_of_mem _ h))
      have sameb := same b _ _ _ _ _ Pb P0 ib tb
      have samec : ∀ q : ℂ, 0 < q.re →
          (q ∈ range (IGBlueprint.Piece.N77_4.extPath c) ↔ q ∈ range (IGBlueprint.Piece.N77_4.extPath (lifted A 1))) := fun q q0 =>
        (same c _ _ _ _ _ Pc P1 ic tc q q0).symm
      have lower : V ⊆ upSet (IGBlueprint.Piece.N77_4.extPath b) := by
        refine (side_of_preconnected Lb Vc fun v hv => (free v hv).1).resolve_right fun d => ?_
        obtain ⟨v, hv⟩ := Vn
        obtain ⟨q, q0, qu⟩ := far b _ _ Pb
        exact half_empty L0 Lb leb sameb ⟨q, q0, qu⟩ v (Vstrip hv).1 (Vg hv).1 (d hv)
      have upper : V ⊆ downSet (IGBlueprint.Piece.N77_4.extPath c) := by
        refine (side_of_preconnected Lc Vc fun v hv => (free v hv).2).resolve_left fun u => ?_
        obtain ⟨v, hv⟩ := Vn
        obtain ⟨q, q0, qu⟩ := far (lifted A 1) _ _ P1
        exact half_empty Lc L1 lec samec ⟨q, q0, qu⟩ v (Vstrip hv).1 (u hv) (Vg hv).2
      exact ⟨_, b, c, _, _, Pb, Pc, ⟨_, hX⟩, hb, hc, eB, eC,
        leg_start _ _ _ hA.start, lower, upper⟩
  exact ⟨F, b, c, h0, h1, Pb, Pc, hX, hb, hc, eB, eC, st, lower, upper, Vc⟩

theorem jordanIn_re_le {J : Set ℂ} {c : ℝ} (h : ∀ x ∈ J, x.re ≤ c) : jordanIn J ⊆ {x | x.re ≤ c} := by
  intro x hx
  by_contra hn
  have hn' : c < x.re := not_le.1 hn
  have sub : {y : ℂ | c < y.re} ⊆ connectedComponentIn Jᶜ x :=
    (convex_halfSpace_re_gt c).isPreconnected.subset_connectedComponentIn hn'
      (fun y hy k => (not_lt.2 (h y k)) hy)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hx.2.subset sub)
  have m : ((max (c + 1) (R + 1) : ℝ) : ℂ) ∈ {y : ℂ | c < y.re} := by
    show c < (max (c + 1) (R + 1) : ℝ)
    exact lt_of_lt_of_le (lt_add_one c) (le_max_left _ _)
  have := (Complex.abs_re_le_norm _).trans (hR _ m)
  rw [Complex.ofReal_re] at this
  exact absurd (((le_max_right _ _).trans (le_abs_self _)).trans this) (by linarith)

/-- The cell of two nested lines which holds a preconnected free set, and the contacts it reaches. -/
theorem cell_of {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {V : Set ℂ}
    (Vc : IsPreconnected V) (Vf : V ⊆ upSet f) (Vg : V ⊆ downSet g) {z : ℂ} (hz : z ∈ V) :
    ∃ s₀ s₁ t₀ t₁, ∃ _ : Cell f g s₀ s₁ t₀ t₁,
      (∀ x ∈ closure V, pk x ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁))) ∧
      ∀ q ∈ closure V, ∀ sq tq τ : ℝ, f sq = q → g tq = q → τ ∈ Ioo (0 : ℝ) 1 →
        IGBlueprint.Lib.N29_5Fin.lt τ = sq → τ = s₀ ∨ τ = s₁ := by
  have Gz : z ∈ Gap f g := ⟨Vf hz, Vg hz⟩
  obtain ⟨s₀, s₁, t₀, t₁, C, hzin, -⟩ := IGBlueprint.Lib.N29_5Fin.exists_cell hf hg hfg Gz
  have pkc := IGBlueprint.Lib.N29_5Fin.continuous_pk
  have inside : pk '' V ⊆ jordanIn (loop f g s₀ s₁ t₀ t₁) := by
    refine InteractingSLE.WangWu.IsPreconnected.subset_jordanIn (C.jordan hf hg)
      (Vc.image _ pkc.continuousOn) (Set.disjoint_left.2 ?_) ⟨pk z, ⟨z, hz, rfl⟩, hzin⟩
    rintro _ ⟨x, hx, rfl⟩
    exact C.gap_off_loop hf hg ⟨Vf hx, Vg hx⟩
  have cl : ∀ x ∈ closure V, pk x ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) := fun x hx =>
    closure_mono inside (image_closure_subset_closure_image pkc (mem_image_of_mem pk hx))
  refine ⟨s₀, s₁, t₀, t₁, C, cl, fun q hq sq tq τ e1 e2 hτ eτ => ?_⟩
  have s0I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨C.s0, C.slt.le.trans C.s1⟩
  have s1I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨C.s0.trans C.slt.le, C.s1⟩
  have at_f : lineArc f τ = pk q := by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hτ, eτ, e1]
  have mem := C.mem_times hf hf hg ⟨Subset.rfl, Subset.rfl⟩ hfg s0I s1I C.slt rfl rfl
    (Ioo_subset_Icc_self hτ) (at_f ▸ cl q hq)
  obtain ⟨τ', hτ', eτ'⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt tq
  have at_g : lineArc g τ' = pk q := by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hτ', eτ', e2]
  rcases mem.1.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases mem.2.eq_or_lt with h' | h'
  · exact Or.inr h'
  exact absurd (at_f.trans at_g.symm) (C.free τ ⟨h, h'⟩ τ' (Ioo_subset_Icc_self hτ'))

/-- A chamber between two contacts: the middle line is in it only between them. -/
theorem between_two {f g k : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hk : ProperLine k)
    (h1 : Below f k) (h2 : Below k g) (hfg : Below f g) {V : Set ℂ} (Vc : IsPreconnected V)
    (Vf : V ⊆ upSet f) (Vg : V ⊆ downSet g) {z : ℂ} (hz : z ∈ V) {tz : ℝ} (ez : k tz = z)
    {q p : ℂ} (hq : q ∈ closure V) (hp : p ∈ closure V) {sq tq aq sp tp ap : ℝ} (q1 : f sq = q)
    (q2 : g tq = q) (q3 : k aq = q) (p1 : f sp = p) (p2 : g tp = p) (p3 : k ap = p)
    (lt : sq < sp) : aq ≤ tz ∧ tz ≤ ap := by
  obtain ⟨s₀, s₁, t₀, t₁, C, cl, ends⟩ := cell_of hf hg hfg Vc Vf Vg hz
  obtain ⟨σ₀, σ₁, a0, a1, a01, e0, e1⟩ := C.exists_times hf hk hg h1 h2
  obtain ⟨σz, hσz, eσz⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt tz
  obtain ⟨τq, hτq, eτq⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt sq
  obtain ⟨τp, hτp, eτp⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt sp
  obtain ⟨αq, hαq, eαq⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt aq
  obtain ⟨αp, hαp, eαp⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt ap
  have mono := IGBlueprint.Lib.N29_5Fin.lt_strictMono
  have mz := C.mem_times hf hk hg h1 h2 a0 a1 a01 e0 e1 (Ioo_subset_Icc_self hσz)
    (by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hσz, eσz, ez]; exact cl z (subset_closure hz))
  have τlt : τq < τp := (mono.lt_iff_lt hτq hτp).1 (by rw [eτq, eτp]; exact lt)
  have cq := ends q hq sq tq τq q1 q2 hτq eτq
  have cp := ends p hp sp tp τp p1 p2 hτp eτp
  have both : τq = s₀ ∧ τp = s₁ := by
    have hs := C.slt
    rcases cq with h | h <;> rcases cp with h' | h'
    · exact absurd τlt (by rw [h, h']; exact lt_irrefl _)
    · exact ⟨h, h'⟩
    · rw [h, h'] at τlt; exact absurd (τlt.trans hs) (lt_irrefl _)
    · exact absurd τlt (by rw [h, h']; exact lt_irrefl _)
  have same : ∀ (x : ℂ) (sx ax τ α σ : ℝ), τ ∈ Ioo (0 : ℝ) 1 → α ∈ Ioo (0 : ℝ) 1 →
      σ ∈ Icc (0 : ℝ) 1 → IGBlueprint.Lib.N29_5Fin.lt τ = sx → f sx = x →
      IGBlueprint.Lib.N29_5Fin.lt α = ax → k ax = x → lineArc k σ = lineArc f τ → α = σ := by
    intro x sx ax τ α σ hτ hα hσ eτ e1 eα e3 e
    refine IGBlueprint.Lib.N29_5Fin.lineArc_injOn hk (Ioo_subset_Icc_self hα) hσ ?_
    rw [e, IGBlueprint.Lib.N29_5Fin.lineArc_mid hα, IGBlueprint.Lib.N29_5Fin.lineArc_mid hτ,
      eα, eτ, e1, e3]
  have u0 : αq = σ₀ := same q sq aq τq αq σ₀ hτq hαq a0 eτq q1 eαq q3 (both.1 ▸ e0)
  have u1 : αp = σ₁ := same p sp ap τp αp σ₁ hτp hαp a1 eτp p1 eαp p3 (both.2 ▸ e1)
  rw [← eαq, ← eσz, ← eαp, u0, u1]
  exact ⟨mono.monotoneOn (u0 ▸ hαq) hσz mz.1, mono.monotoneOn hσz (u1 ▸ hαp) mz.2⟩

/-- A chamber which reaches further to the right than the lines before a contact starts there. -/
theorem after_one {f g k : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hk : ProperLine k)
    (h1 : Below f k) (h2 : Below k g) (hfg : Below f g) {V : Set ℂ} (Vc : IsPreconnected V)
    (Vf : V ⊆ upSet f) (Vg : V ⊆ downSet g) {z : ℂ} (hz : z ∈ V) {tz : ℝ} (ez : k tz = z)
    {q w : ℂ} (hq : q ∈ closure V) (hw : w ∈ closure V) {sq tq aq r : ℝ} (q1 : f sq = q)
    (q2 : g tq = q) (q3 : k aq = q) (fr : ∀ t ≤ sq, (f t).re ≤ r) (gr : ∀ t ≤ tq, (g t).re ≤ r)
    (rw' : r < w.re) : aq ≤ tz := by
  obtain ⟨s₀, s₁, t₀, t₁, C, cl, ends⟩ := cell_of hf hg hfg Vc Vf Vg hz
  obtain ⟨σ₀, σ₁, a0, a1, a01, e0, e1⟩ := C.exists_times hf hk hg h1 h2
  obtain ⟨σz, hσz, eσz⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt tz
  obtain ⟨τq, hτq, eτq⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt sq
  obtain ⟨αq, hαq, eαq⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt aq
  have mono := IGBlueprint.Lib.N29_5Fin.lt_strictMono
  have mz := C.mem_times hf hk hg h1 h2 a0 a1 a01 e0 e1 (Ioo_subset_Icc_self hσz)
    (by rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid hσz, eσz, ez]; exact cl z (subset_closure hz))
  rcases ends q hq sq tq τq q1 q2 hτq eτq with h | h
  · have u0 : αq = σ₀ := by
      refine IGBlueprint.Lib.N29_5Fin.lineArc_injOn hk (Ioo_subset_Icc_self hαq) a0 ?_
      rw [e0, ← h, IGBlueprint.Lib.N29_5Fin.lineArc_mid hαq,
        IGBlueprint.Lib.N29_5Fin.lineArc_mid hτq, eαq, eτq, q1, q3]
    rw [← eαq, ← eσz, u0]
    exact mono.monotoneOn (u0 ▸ hαq) hσz mz.1
  exfalso
  have sm := IGBlueprint.Lib.N29_5Fin.strictMono_squeeze
  have low : (-1 : ℝ) ≤ squeeze r :=
    (abs_lt.1 (IGBlueprint.Lib.N29_5Fin.abs_squeeze_lt r)).1.le
  have arc : ∀ (d : ℝ → ℂ) (τ sd : ℝ), τ ∈ Ioo (0 : ℝ) 1 → IGBlueprint.Lib.N29_5Fin.lt τ = sd →
      (∀ t ≤ sd, (d t).re ≤ r) → ∀ u ≤ τ, (lineArc d u).re ≤ squeeze r := by
    intro d τ sd hτ eτ dr u hu
    rcases le_or_gt u 0 with u0 | u0
    · have : lineArc d u = -1 := by rw [lineArc, if_pos u0]
      rw [this]
      simpa using low
    have uI : u ∈ Ioo (0 : ℝ) 1 := ⟨u0, hu.trans_lt hτ.2⟩
    rw [IGBlueprint.Lib.N29_5Fin.lineArc_mid uI, IGBlueprint.Lib.N29_5Fin.pk_re]
    exact sm.monotone (dr _ (eτ ▸ mono.monotoneOn uI hτ hu))
  obtain ⟨τ', hτ', eτ'⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt tq
  have t1 : t₁ = τ' := by
    refine IGBlueprint.Lib.N29_5Fin.lineArc_injOn hg ⟨C.t0.trans C.tlt.le, C.t1⟩
      (Ioo_subset_Icc_self hτ') ?_
    rw [← C.closing, ← h, IGBlueprint.Lib.N29_5Fin.lineArc_mid hτq,
      IGBlueprint.Lib.N29_5Fin.lineArc_mid hτ', eτq, eτ', q1, q2]
  have onloop : ∀ x ∈ loop f g s₀ s₁ t₀ t₁, x.re ≤ squeeze r := by
    rintro x (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact arc f τq sq hτq eτq fr u (h ▸ hu.2)
    · exact arc g τ' tq hτ' eτ' gr u (t1 ▸ hu.2)
  have closed : IsClosed {x : ℂ | x.re ≤ squeeze r} :=
    isClosed_le Complex.continuous_re continuous_const
  have := closure_minimal (jordanIn_re_le onloop) closed (cl w hw)
  have this : (pk w).re ≤ squeeze r := this
  rw [IGBlueprint.Lib.N29_5Fin.pk_re] at this
  exact absurd (sm.le_iff_le.1 this) (not_le.2 rw')

end IGBlueprint.Piece.ChamberTime


/-! ### Two translates of a line which touch, and a line between them (for `paths_outside`) -/

namespace IGBlueprint.Lib.N29_5Fin
open Set Filter Topology Metric Bornology
open IGBlueprint.Lib.N29_1
open InteractingSLE.WangWu (jordanIn)

variable {f g : ℝ → ℂ}

theorem po_contact (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {x x' y y' : ℝ}
    (h : f x = g y) (h' : f x' = g y') : x ≤ x' ↔ y ≤ y' := by
  obtain ⟨s, hs, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt x
  obtain ⟨s', hs', rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt x'
  obtain ⟨t, ht, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt y
  obtain ⟨t', ht', rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt y'
  have e1 : lineArc f s = lineArc g t := by rw [lineArc_mid hs, lineArc_mid ht, h]
  have e2 : lineArc f s' = lineArc g t' := by rw [lineArc_mid hs', lineArc_mid ht', h']
  have key := contact_le_iff hf hg hfg (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs')
    (Ioo_subset_Icc_self ht') e1 e2
  rw [IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le hs hs',
    IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le ht ht']
  exact key

theorem po_tendsto (hf : ProperLine f) : Tendsto f (cocompact ℝ) (cocompact ℂ) := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded,
    ← tendsto_norm_atTop_iff_cobounded]
  constructor
  · refine tendsto_atTop_mono (fun x => ?_) (tendsto_neg_atBot_atTop.comp hf.lo)
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  · exact tendsto_atTop_mono (fun x => (le_abs_self _).trans (Complex.abs_re_le_norm _)) hf.hi

theorem po_closed (hf : ProperLine f) {S : Set ℝ} (hS : IsClosed S) : IsClosed (f '' S) :=
  (isProperMap_iff_tendsto_cocompact.2 ⟨hf.cont, po_tendsto hf⟩).isClosedMap S hS

theorem po_re_le (hf : ProperLine f) (σ : ℝ) : ∃ M, ∀ x ≤ σ, (f x).re ≤ M := by
  obtain ⟨x₀, h₀⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_le_atBot 0))
  obtain ⟨B, hB⟩ := (isCompact_Icc.image (s := Icc x₀ σ) (Complex.continuous_re.comp hf.cont)).bddAbove
  refine ⟨max 0 B, fun x hx => ?_⟩
  rcases le_total x x₀ with h | h
  · exact (h₀ x h).trans (le_max_left _ _)
  · exact (hB ⟨x, ⟨h, hx⟩, rfl⟩).trans (le_max_right _ _)

theorem po_le_re (hf : ProperLine f) (σ : ℝ) : ∃ m, ∀ x, σ ≤ x → m ≤ (f x).re := by
  obtain ⟨x₀, h₀⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_ge_atTop 0))
  obtain ⟨B, hB⟩ := (isCompact_Icc.image (s := Icc σ x₀) (Complex.continuous_re.comp hf.cont)).bddBelow
  refine ⟨min 0 B, fun x hx => ?_⟩
  rcases le_total x₀ x with h | h
  · exact (min_le_left _ _).trans (h₀ x h)
  · exact (min_le_right _ _).trans (hB ⟨x, ⟨hx, h⟩, rfl⟩)

theorem po_far_closed {K : Set ℂ} (hK : IsClosed K) (p : ℂ → Prop) :
    IsClosed {z : ℂ | ∀ w, JoinedIn Kᶜ z w → p w} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  simp only [mem_compl_iff, mem_setOf_eq, not_forall] at hz
  obtain ⟨w, hw, hp⟩ := hz
  obtain ⟨ε, εp, hε⟩ := Metric.isOpen_iff.1 hK.isOpen_compl z hw.source_mem
  refine ⟨ε, εp, fun z' hz' h => hp (h w (JoinedIn.trans ?_ hw))⟩
  have pc := (convex_ball z ε).isPathConnected ⟨z, mem_ball_self εp⟩
  exact (pc.joinedIn z' hz' z (mem_ball_self εp)).mono hε

/-- The first exit of an open set on a path which avoids one point. -/
theorem po_exit {V : Set ℂ} {q z ξ : ℂ} (hV : IsOpen V) (hz : z ∈ V) (hξ : ξ ∉ V) (hzq : z ≠ q) (hξq : ξ ≠ q) :
    ∃ w, w ∈ closure V ∧ w ∉ V ∧ w ≠ q ∧ JoinedIn (insert w V) z w := by
  have h1 : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have j : JoinedIn ({q}ᶜ : Set ℂ) z ξ :=
    (isPathConnected_compl_singleton_of_one_lt_rank h1 q).joinedIn z hzq ξ hξq
  set γ := j.somePath with hγ
  have cl : IsClosed {t : unitInterval | γ t ∉ V} := (hV.preimage γ.continuous).isClosed_compl
  obtain ⟨t₀, ht₀, least⟩ := cl.isCompact.exists_isLeast ⟨1, by simpa using hξ⟩
  have t0pos : (0 : ℝ) < t₀ := by
    refine lt_of_le_of_ne t₀.2.1 fun h => ht₀ ?_
    have : t₀ = 0 := Subtype.ext h.symm
    rw [this, γ.source]; exact hz
  have before : ∀ t : unitInterval, t < t₀ → γ t ∈ V := fun t ht => by
    by_contra h
    exact absurd (least h) (not_le.2 ht)
  set c : ℝ → ℂ := fun s => γ.extend (s * t₀) with hc
  have cc : Continuous c := γ.continuous_extend.comp (continuous_id.mul continuous_const)
  have c1 : c 1 = γ t₀ := by
    simp only [hc, one_mul]; exact γ.extend_extends' t₀
  have cin : ∀ s ∈ Ico (0 : ℝ) 1, c s ∈ V := by
    intro s hs
    have m : s * t₀ ∈ unitInterval :=
      ⟨mul_nonneg hs.1 t₀.2.1, mul_le_one₀ hs.2.le t₀.2.1 t₀.2.2⟩
    have : c s = γ ⟨s * t₀, m⟩ := γ.extend_extends' ⟨_, m⟩
    rw [this]
    refine before _ ?_
    change s * t₀ < t₀
    exact mul_lt_of_lt_one_left t0pos hs.2
  refine ⟨γ t₀, ?_, ht₀, j.somePath_mem t₀, ?_⟩
  · rw [← c1]
    have : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one
    exact map_mem_closure cc this cin
  · refine JoinedIn.ofLine (f := c) cc.continuousOn ?_ c1 ?_
    · simp [hc]
    · rintro _ ⟨s, hs, rfl⟩
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h, c1]; exact mem_insert _ _
      · exact mem_insert_of_mem _ (cin s ⟨hs.1, h⟩)

theorem po_off_up (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {σ τ x x' : ℝ} (hq : f σ = g τ)
    (hx : σ < x) (hx' : x ≤ x') : f x' ∉ f '' Iic σ ∪ g '' Iic τ := by
  rintro (⟨a, ha, e⟩ | ⟨y, hy, e⟩)
  · exact absurd (hf.inj e ▸ ha : x' ≤ σ) (not_le.2 (hx.trans_le hx'))
  · exact absurd ((po_contact hf hg hfg e.symm hq).2 hy) (not_le.2 (hx.trans_le hx'))

theorem po_off_down (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {σ τ x x' : ℝ} (hq : f σ = g τ)
    (hx : x < σ) (hx' : x' ≤ x) : f x' ∉ f '' Ici σ ∪ g '' Ici τ := by
  rintro (⟨a, ha, e⟩ | ⟨y, hy, e⟩)
  · exact absurd (hf.inj e ▸ ha : σ ≤ x') (not_le.2 (hx'.trans_lt hx))
  · exact absurd ((po_contact hf hg hfg hq e.symm).2 hy) (not_le.2 (hx'.trans_lt hx))

theorem po_off_up' (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {σ τ y y' : ℝ} (hq : f σ = g τ)
    (hy : τ < y) (hy' : y ≤ y') : g y' ∉ f '' Iic σ ∪ g '' Iic τ := by
  rintro (⟨a, ha, e⟩ | ⟨b, hb, e⟩)
  · exact absurd ((po_contact hf hg hfg e hq).1 ha) (not_le.2 (hy.trans_le hy'))
  · exact absurd (hg.inj e ▸ hb : y' ≤ τ) (not_le.2 (hy.trans_le hy'))

theorem po_off_down' (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {σ τ y y' : ℝ} (hq : f σ = g τ)
    (hy : y < τ) (hy' : y' ≤ y) : g y' ∉ f '' Ici σ ∪ g '' Ici τ := by
  rintro (⟨a, ha, e⟩ | ⟨b, hb, e⟩)
  · exact absurd ((po_contact hf hg hfg hq e).1 ha) (not_le.2 (hy'.trans_lt hy))
  · exact absurd (hg.inj e ▸ hb : τ ≤ y') (not_le.2 (hy'.trans_lt hy))

/-- Along a proper line, from `x` to a far point, inside a set which the tail misses. -/
theorem po_tail_down (hf : ProperLine f) {K : Set ℂ} {x : ℝ} (h : ∀ x' ≤ x, f x' ∉ K) (m : ℝ) :
    ∃ w, JoinedIn Kᶜ (f x) w ∧ w.re < m := by
  obtain ⟨x', h1, h2⟩ := ((hf.lo.eventually (eventually_lt_atBot m)).and (eventually_le_atBot x)).exists
  have pc := ((convex_Icc x' x).isPathConnected (nonempty_Icc.2 h2)).image hf.cont
  refine ⟨f x', (pc.joinedIn _ ⟨x, ⟨h2, le_rfl⟩, rfl⟩ _ ⟨x', ⟨le_rfl, h2⟩, rfl⟩).mono ?_, h1⟩
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs.2

theorem po_tail_up (hf : ProperLine f) {K : Set ℂ} {x : ℝ} (h : ∀ x', x ≤ x' → f x' ∉ K) (M : ℝ) :
    ∃ w, JoinedIn Kᶜ (f x) w ∧ M < w.re := by
  obtain ⟨x', h1, h2⟩ := ((hf.hi.eventually (eventually_gt_atTop M)).and (eventually_ge_atTop x)).exists
  have pc := ((convex_Icc x x').isPathConnected (nonempty_Icc.2 h2)).image hf.cont
  refine ⟨f x', (pc.joinedIn _ ⟨x, ⟨le_rfl, h2⟩, rfl⟩ _ ⟨x', ⟨h2, le_rfl⟩, rfl⟩).mono ?_, h1⟩
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs.1

/-- A point of the closed gap other than the contact is on exactly one side of the contact. -/
theorem po_side (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {σ τ : ℝ} (hq : f σ = g τ) {M m : ℝ}
    (hM1 : ∀ x ≤ σ, (f x).re ≤ M) (hM2 : ∀ y ≤ τ, (g y).re ≤ M) (hm1 : ∀ x, σ ≤ x → m ≤ (f x).re)
    (hm2 : ∀ y, τ ≤ y → m ≤ (g y).re) {z : ℂ} (hzf : z ∈ closure (upSet f)) (hzg : z ∈ closure (downSet g))
    (hzq : z ≠ f σ) :
    ((∀ w, JoinedIn (f '' Iic σ ∪ g '' Iic τ)ᶜ z w → w.re ≤ M) ∧
        ¬ ∀ w, JoinedIn (f '' Ici σ ∪ g '' Ici τ)ᶜ z w → m ≤ w.re) ∨
      ((∀ w, JoinedIn (f '' Ici σ ∪ g '' Ici τ)ᶜ z w → m ≤ w.re) ∧
        ¬ ∀ w, JoinedIn (f '' Iic σ ∪ g '' Iic τ)ᶜ z w → w.re ≤ M) := by
  set K1 := f '' Iic σ ∪ g '' Iic τ with hK1
  set K2 := f '' Ici σ ∪ g '' Ici τ with hK2
  have first : z ∈ K1 → (∀ w, JoinedIn K1ᶜ z w → w.re ≤ M) := fun h w hw => absurd h hw.source_mem
  have second : z ∈ K2 → (∀ w, JoinedIn K2ᶜ z w → m ≤ w.re) := fun h w hw => absurd h hw.source_mem
  have not1 : (∃ w, JoinedIn K1ᶜ z w ∧ M < w.re) → ¬ ∀ w, JoinedIn K1ᶜ z w → w.re ≤ M :=
    fun ⟨w, hw, h⟩ H => absurd (H w hw) (not_le.2 h)
  have not2 : (∃ w, JoinedIn K2ᶜ z w ∧ w.re < m) → ¬ ∀ w, JoinedIn K2ᶜ z w → m ≤ w.re :=
    fun ⟨w, hw, h⟩ H => absurd (H w hw) (not_le.2 h)
  by_cases rf : z ∈ range f
  · obtain ⟨x, rfl⟩ := rf
    rcases lt_trichotomy x σ with h | h | h
    · exact Or.inl ⟨first (Or.inl ⟨x, h.le, rfl⟩),
        not2 (po_tail_down hf (fun x' hx' => po_off_down hf hg hfg hq h hx') m)⟩
    · exact absurd (by rw [h]) hzq
    · exact Or.inr ⟨second (Or.inl ⟨x, h.le, rfl⟩),
        not1 (po_tail_up hf (fun x' hx' => po_off_up hf hg hfg hq h hx') M)⟩
  by_cases rg : z ∈ range g
  · obtain ⟨y, rfl⟩ := rg
    rcases lt_trichotomy y τ with h | h | h
    · exact Or.inl ⟨first (Or.inr ⟨y, h.le, rfl⟩),
        not2 (po_tail_down hg (fun y' hy' => po_off_down' hf hg hfg hq h hy') m)⟩
    · exact absurd (by rw [h, hq]) hzq
    · exact Or.inr ⟨second (Or.inr ⟨y, h.le, rfl⟩),
        not1 (po_tail_up hg (fun y' hy' => po_off_up' hf hg hfg hq h hy') M)⟩
  obtain ⟨ofU, ofD, ofdis, ofcov, -⟩ := hf.sides'
  obtain ⟨ogU, ogD, ogdis, ogcov, -⟩ := hg.sides'
  have zG : z ∈ Gap f g := by
    constructor
    · have : z ∈ upSet f ∪ downSet f := by rw [ofcov]; exact rf
      refine this.resolve_right fun h => ?_
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hzf _ ofD h
      exact Set.disjoint_left.1 ofdis w2 w1
    · have : z ∈ upSet g ∪ downSet g := by rw [ogcov]; exact rg
      refine this.resolve_left fun h => ?_
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hzg _ ogU h
      exact Set.disjoint_left.1 ogdis w1 w2
  obtain ⟨s₀, s₁, t₀, t₁, h, hin, -⟩ := exists_cell hf hg hfg zG
  set V := connectedComponentIn (Gap f g) z with hVdef
  have Vo : IsOpen V := (ofU.inter ogD).connectedComponentIn
  have zV : z ∈ V := mem_connectedComponentIn zG
  have Veq : V = pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁) := h.comp_eq hf hg hfg hin
  have VG : V ⊆ Gap f g := connectedComponentIn_subset _ _
  have loopc : IsClosed (loop f g s₀ s₁ t₀ t₁) :=
    ((isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hf).mono h.sIcc)).union
      (isCompact_Icc.image_of_continuousOn ((lineArc_continuousOn hg).mono h.tIcc))).isClosed
  -- the boundary of the component lies on the boundary curve
  have front : ∀ w ∈ closure V, w ∉ V → pk w ∈ loop f g s₀ s₁ t₀ t₁ := by
    intro w hw hwV
    by_contra hl
    refine hwV ?_
    rw [Veq]
    have cl : pk w ∈ closure (jordanIn (loop f g s₀ s₁ t₀ t₁)) :=
      map_mem_closure continuous_pk hw fun a ha => by rw [Veq] at ha; exact ha
    obtain ⟨u, uc, uin⟩ := mem_closure_iff.1 cl _ (loopc.isOpen_compl.connectedComponentIn (x := pk w))
      (mem_connectedComponentIn hl)
    refine ⟨hl, ?_⟩
    rw [connectedComponentIn_eq uc]
    exact uin.2
  have So : (upSet f).Nonempty := ⟨z, zG.1⟩
  obtain ⟨S, hS, eS⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt σ
  obtain ⟨T, hT, eT⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt τ
  have eST : lineArc f S = lineArc g T := by rw [lineArc_mid hS, lineArc_mid hT, eS, eT, hq]
  have where_ : s₁ ≤ S ∨ S ≤ s₀ := by
    rcases le_or_gt s₁ S with h1 | h1
    · exact Or.inl h1
    rcases le_or_gt S s₀ with h2 | h2
    · exact Or.inr h2
    exact absurd eST (h.free S ⟨h2, h1⟩ T (Ioo_subset_Icc_self hT))
  have s0I : s₀ ∈ Icc (0 : ℝ) 1 := h.sIcc (left_mem_Icc.2 h.slt.le)
  have s1I : s₁ ∈ Icc (0 : ℝ) 1 := h.sIcc (right_mem_Icc.2 h.slt.le)
  have t0I : t₀ ∈ Icc (0 : ℝ) 1 := h.tIcc (left_mem_Icc.2 h.tlt.le)
  have t1I : t₁ ∈ Icc (0 : ℝ) 1 := h.tIcc (right_mem_Icc.2 h.tlt.le)
  -- where the boundary points are
  have onf : ∀ w : ℂ, ∀ s ∈ Icc s₀ s₁, lineArc f s = pk w → s ∈ Ioo (0 : ℝ) 1 ∧ w = f (IGBlueprint.Lib.N29_5Fin.lt s) := by
    intro w s hs he
    have h1 := mem_Ioo_of_Diam (h.sIcc hs) (he ▸ pk_mem w)
    rw [lineArc_mid h1] at he
    exact ⟨h1, (pk_injective he).symm⟩
  have ong : ∀ w : ℂ, ∀ t ∈ Icc t₀ t₁, lineArc g t = pk w → t ∈ Ioo (0 : ℝ) 1 ∧ w = g (IGBlueprint.Lib.N29_5Fin.lt t) := by
    intro w t ht he
    have h1 := mem_Ioo_of_Diam (h.tIcc ht) (he ▸ pk_mem w)
    rw [lineArc_mid h1] at he
    exact ⟨h1, (pk_injective he).symm⟩
  have stay : ∀ (K : Set ℂ), (∀ w, pk w ∈ loop f g s₀ s₁ t₀ t₁ → w ∈ K) → ∀ w, JoinedIn Kᶜ z w → w ∈ V := by
    intro K hK w hw
    have pre : IsPreconnected (range hw.somePath) := (isConnected_range hw.somePath.continuous).isPreconnected
    refine pre.subset_of_closure_inter_subset Vo ⟨z, ⟨0, hw.somePath.source⟩, zV⟩ ?_ ⟨1, hw.somePath.target⟩
    rintro a ⟨ha, t, rfl⟩
    by_contra hn
    exact hw.somePath_mem t (hK _ (front _ ha hn))
  have bounded : ∀ (E : Set ℂ), Convex ℝ E → ¬ IsBounded E → Disjoint E (loop f g s₀ s₁ t₀ t₁) →
      ∀ w ∈ V, pk w ∉ E := by
    intro E Ec Eu Ed w hw hwE
    rw [Veq] at hw
    refine Eu (hw.2.subset ?_)
    exact Ec.isPreconnected.subset_connectedComponentIn hwE fun a ha => Set.disjoint_left.1 Ed ha
  have zq : f σ ∉ Gap f g := fun h => (range_notMem_sides hf σ).1 h.1
  rcases where_ with hS1 | hS0
  · have hT1 : t₁ ≤ T := (contact_le_iff hf hg hfg s1I t1I (Ioo_subset_Icc_self hS)
      (Ioo_subset_Icc_self hT) h.closing eST).1 hS1
    have onK : ∀ w, pk w ∈ loop f g s₀ s₁ t₀ t₁ → w ∈ K1 := by
      rintro w (⟨s, hs, he⟩ | ⟨t, ht, he⟩)
      · obtain ⟨h1, rfl⟩ := onf w s hs he
        refine Or.inl ⟨_, ?_, rfl⟩
        rw [← eS]
        exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le h1 hS).2 (hs.2.trans hS1)
      · obtain ⟨h1, rfl⟩ := ong w t ht he
        refine Or.inr ⟨_, ?_, rfl⟩
        rw [← eT]
        exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le h1 hT).2 (ht.2.trans hT1)
    have Vre : ∀ w ∈ V, w.re ≤ M := by
      intro w hw
      by_contra hc
      set r := IGBlueprint.squeeze M with hr
      have r1 : -1 < r ∧ r < 1 := abs_lt.1 (IGBlueprint.Lib.N29_5Fin.abs_squeeze_lt M)
      refine bounded {ζ : ℂ | r < ζ.re} (convex_halfSpace_re_gt r) ?_ ?_ w hw ?_
      · intro hb
        obtain ⟨C, hC⟩ := hb.exists_norm_le
        have : ((max C r + 1 : ℝ) : ℂ) ∈ {ζ : ℂ | r < ζ.re} := by
          simp only [mem_setOf_eq, Complex.ofReal_re]
          exact (le_max_right C r).trans_lt (lt_add_one _)
        have := (Complex.re_le_norm _).trans (hC _ this)
        rw [Complex.ofReal_re] at this
        exact absurd ((le_max_left C r).trans_lt (lt_add_one _)) (not_lt.2 this)
      · refine Set.disjoint_left.2 fun ζ (hζ : r < ζ.re) hl => ?_
        have no : ∀ u : ℝ → ℂ, ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 → a < 1 →
            (∀ b ∈ Ioo (0 : ℝ) 1, b ≤ a → (u (IGBlueprint.Lib.N29_5Fin.lt b)).re ≤ M) → lineArc u a ≠ ζ := by
          intro u a ha a1 hu e
          rcases eq_or_lt_of_le ha.1 with h0 | h0
          · rw [← h0, lineArc_zero] at e
            rw [← e] at hζ
            simp at hζ
            exact absurd hζ (not_lt.2 r1.1.le)
          · rw [lineArc_mid ⟨h0, a1⟩] at e
            rw [← e, pk_re] at hζ
            exact absurd hζ (not_lt.2 (IGBlueprint.Lib.N29_5Fin.strictMono_squeeze.monotone
              (hu a ⟨h0, a1⟩ le_rfl)))
        rcases hl with ⟨s, hs, he⟩ | ⟨t, ht, he⟩
        · refine no f s (h.sIcc hs) ((hs.2.trans hS1).trans_lt hS.2) (fun b hb hbs => hM1 _ ?_) he
          rw [← eS]
          exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le hb hS).2 (hbs.trans (hs.2.trans hS1))
        · refine no g t (h.tIcc ht) ((ht.2.trans hT1).trans_lt hT.2) (fun b hb hbt => hM2 _ ?_) he
          rw [← eT]
          exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le hb hT).2 (hbt.trans (ht.2.trans hT1))
      · show r < (pk w).re
        rw [pk_re]
        exact IGBlueprint.Lib.N29_5Fin.strictMono_squeeze (not_le.1 hc)
    refine Or.inl ⟨fun w hw => Vre w (stay K1 onK w hw), ?_⟩
    set ξ : ℂ := ((max M (f σ).re + 1 : ℝ) : ℂ) with hξ
    have ξV : ξ ∉ V := fun hc => by
      have := Vre ξ hc
      rw [hξ, Complex.ofReal_re] at this
      exact absurd ((le_max_left M (f σ).re).trans_lt (lt_add_one _)) (not_lt.2 this)
    have ξq : ξ ≠ f σ := fun e => by
      have := congrArg Complex.re e
      rw [hξ, Complex.ofReal_re] at this
      exact absurd ((le_max_right M (f σ).re).trans_lt (lt_add_one _)) (not_lt.2 this.le)
    obtain ⟨w, w1, w2, w3, j⟩ := po_exit Vo zV ξV hzq ξq
    have V2 : V ⊆ K2ᶜ := by
      rintro a ha (⟨x, -, rfl⟩ | ⟨y, -, rfl⟩)
      · exact (range_notMem_sides hf x).1 (VG ha).1
      · exact (range_notMem_sides hg y).2 (VG ha).2
    have from_w : w ∉ K2 ∧ ∃ w', JoinedIn K2ᶜ w w' ∧ w'.re < m := by
      rcases onK w (front w w1 w2) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · have xs : x < σ := lt_of_le_of_ne hx fun e => w3 (by rw [e])
        exact ⟨po_off_down hf hg hfg hq xs le_rfl,
          po_tail_down hf (fun x' hx' => po_off_down hf hg hfg hq xs hx') m⟩
      · have ys : y < τ := lt_of_le_of_ne hy fun e => w3 (by rw [e, hq])
        exact ⟨po_off_down' hf hg hfg hq ys le_rfl,
          po_tail_down hg (fun y' hy' => po_off_down' hf hg hfg hq ys hy') m⟩
    obtain ⟨wK, w', j', hw'⟩ := from_w
    exact not2 ⟨w', (j.mono (insert_subset wK V2)).trans j', hw'⟩
  · have hT0 : T ≤ t₀ := (contact_le_iff hf hg hfg (Ioo_subset_Icc_self hS) (Ioo_subset_Icc_self hT)
      s0I t0I eST h.opening).1 hS0
    have onK : ∀ w, pk w ∈ loop f g s₀ s₁ t₀ t₁ → w ∈ K2 := by
      rintro w (⟨s, hs, he⟩ | ⟨t, ht, he⟩)
      · obtain ⟨h1, rfl⟩ := onf w s hs he
        refine Or.inl ⟨_, ?_, rfl⟩
        rw [← eS]
        exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le hS h1).2 (hS0.trans hs.1)
      · obtain ⟨h1, rfl⟩ := ong w t ht he
        refine Or.inr ⟨_, ?_, rfl⟩
        rw [← eT]
        exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le hT h1).2 (hT0.trans ht.1)
    have Vre : ∀ w ∈ V, m ≤ w.re := by
      intro w hw
      by_contra hc
      set r := IGBlueprint.squeeze m with hr
      have r1 : -1 < r ∧ r < 1 := abs_lt.1 (IGBlueprint.Lib.N29_5Fin.abs_squeeze_lt m)
      refine bounded {ζ : ℂ | ζ.re < r} (convex_halfSpace_re_lt r) ?_ ?_ w hw ?_
      · intro hb
        obtain ⟨C, hC⟩ := hb.exists_norm_le
        have : ((-(max C (-r) + 1) : ℝ) : ℂ) ∈ {ζ : ℂ | ζ.re < r} := by
          simp only [mem_setOf_eq, Complex.ofReal_re]
          linarith [le_max_right C (-r)]
        have := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hC _ this))
        rw [Complex.ofReal_re, neg_neg] at this
        exact absurd ((le_max_left C (-r)).trans_lt (lt_add_one _)) (not_lt.2 this)
      · refine Set.disjoint_left.2 fun ζ (hζ : ζ.re < r) hl => ?_
        have no : ∀ u : ℝ → ℂ, ∀ a : ℝ, a ∈ Icc (0 : ℝ) 1 → 0 < a →
            (∀ b ∈ Ioo (0 : ℝ) 1, a ≤ b → m ≤ (u (IGBlueprint.Lib.N29_5Fin.lt b)).re) → lineArc u a ≠ ζ := by
          intro u a ha a0 hu e
          rcases eq_or_lt_of_le ha.2 with h0 | h0
          · rw [h0, lineArc_one] at e
            rw [← e] at hζ
            simp at hζ
            exact absurd hζ (not_lt.2 r1.2.le)
          · rw [lineArc_mid ⟨a0, h0⟩] at e
            rw [← e, pk_re] at hζ
            exact absurd hζ (not_lt.2 (IGBlueprint.Lib.N29_5Fin.strictMono_squeeze.monotone
              (hu a ⟨a0, h0⟩ le_rfl)))
        rcases hl with ⟨s, hs, he⟩ | ⟨t, ht, he⟩
        · refine no f s (h.sIcc hs) (hS.1.trans_le (hS0.trans hs.1)) (fun b hb hbs => hm1 _ ?_) he
          rw [← eS]
          exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le hS hb).2 ((hS0.trans hs.1).trans hbs)
        · refine no g t (h.tIcc ht) (hT.1.trans_le (hT0.trans ht.1)) (fun b hb hbt => hm2 _ ?_) he
          rw [← eT]
          exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le hT hb).2 ((hT0.trans ht.1).trans hbt)
      · show (pk w).re < r
        rw [pk_re]
        exact IGBlueprint.Lib.N29_5Fin.strictMono_squeeze (not_le.1 hc)
    refine Or.inr ⟨fun w hw => Vre w (stay K2 onK w hw), ?_⟩
    set ξ : ℂ := ((-(max (-m) (-(f σ).re) + 1) : ℝ) : ℂ) with hξ
    have ξV : ξ ∉ V := fun hc => by
      have := Vre ξ hc
      rw [hξ, Complex.ofReal_re] at this
      linarith [le_max_left (-m) (-(f σ).re)]
    have ξq : ξ ≠ f σ := fun e => by
      have := congrArg Complex.re e
      rw [hξ, Complex.ofReal_re] at this
      linarith [le_max_right (-m) (-(f σ).re)]
    obtain ⟨w, w1, w2, w3, j⟩ := po_exit Vo zV ξV hzq ξq
    have V1 : V ⊆ K1ᶜ := by
      rintro a ha (⟨x, -, rfl⟩ | ⟨y, -, rfl⟩)
      · exact (range_notMem_sides hf x).1 (VG ha).1
      · exact (range_notMem_sides hg y).2 (VG ha).2
    have from_w : w ∉ K1 ∧ ∃ w', JoinedIn K1ᶜ w w' ∧ M < w'.re := by
      rcases onK w (front w w1 w2) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · have xs : σ < x := lt_of_le_of_ne hx fun e => w3 (by rw [e])
        exact ⟨po_off_up hf hg hfg hq xs le_rfl,
          po_tail_up hf (fun x' hx' => po_off_up hf hg hfg hq xs hx') M⟩
      · have ys : τ < y := lt_of_le_of_ne hy fun e => w3 (by rw [← e, hq])
        exact ⟨po_off_up' hf hg hfg hq ys le_rfl,
          po_tail_up hg (fun y' hy' => po_off_up' hf hg hfg hq ys hy') M⟩
    obtain ⟨wK, w', j', hw'⟩ := from_w
    exact not1 ⟨w', (j.mono (insert_subset wK V1)).trans j', hw'⟩

/-- **A line between two translates which touch goes through the contact, and is on the near side before it.** -/
theorem po_passes (hf : ProperLine f) (hg : ProperLine g) (hfg : Below f g) {σ τ : ℝ} (hq : f σ = g τ) {b : ℝ → ℂ}
    (hb : ProperLine b) (hbf : ∀ r, b r ∈ closure (upSet f)) (hbg : ∀ r, b r ∈ closure (downSet g)) :
    ∃ r₁ M, b r₁ = f σ ∧ ∀ r ≤ r₁, ∀ w, JoinedIn (f '' Iic σ ∪ g '' Iic τ)ᶜ (b r) w → w.re ≤ M := by
  obtain ⟨M1, h1⟩ := po_re_le hf σ
  obtain ⟨M2, h2⟩ := po_re_le hg τ
  obtain ⟨m1, k1⟩ := po_le_re hf σ
  obtain ⟨m2, k2⟩ := po_le_re hg τ
  set M := max M1 M2 with hM
  set m := min m1 m2 with hm
  have hM1 : ∀ x ≤ σ, (f x).re ≤ M := fun x hx => (h1 x hx).trans (le_max_left _ _)
  have hM2 : ∀ y ≤ τ, (g y).re ≤ M := fun y hy => (h2 y hy).trans (le_max_right _ _)
  have hm1 : ∀ x, σ ≤ x → m ≤ (f x).re := fun x hx => (min_le_left _ _).trans (k1 x hx)
  have hm2 : ∀ y, τ ≤ y → m ≤ (g y).re := fun y hy => (min_le_right _ _).trans (k2 y hy)
  set K1 := f '' Iic σ ∪ g '' Iic τ with hK1
  set K2 := f '' Ici σ ∪ g '' Ici τ with hK2
  have K1c : IsClosed K1 := (po_closed hf isClosed_Iic).union (po_closed hg isClosed_Iic)
  have K2c : IsClosed K2 := (po_closed hf isClosed_Ici).union (po_closed hg isClosed_Ici)
  set A := b ⁻¹' {z : ℂ | ∀ w, JoinedIn K1ᶜ z w → w.re ≤ M} with hA
  set B := b ⁻¹' {z : ℂ | ∀ w, JoinedIn K2ᶜ z w → m ≤ w.re} with hB
  have Ac : IsClosed A := (po_far_closed K1c _).preimage hb.cont
  have Bc : IsClosed B := (po_far_closed K2c _).preimage hb.cont
  have side : ∀ r, b r ≠ f σ → (r ∈ A ∧ r ∉ B) ∨ (r ∈ B ∧ r ∉ A) := fun r hr =>
    po_side hf hg hfg hq hM1 hM2 hm1 hm2 (hbf r) (hbg r) hr
  have both : ∀ r, b r = f σ → r ∈ A ∪ B := by
    intro r e
    refine Or.inl fun w hw => absurd (show b r ∈ K1 from ?_) hw.source_mem
    rw [e]
    exact Or.inl ⟨σ, self_mem_Iic, rfl⟩
  have cover : ∀ r, r ∈ A ∪ B := fun r => by
    by_cases e : b r = f σ
    · exact both r e
    rcases side r e with h | h
    exacts [Or.inl h.1, Or.inr h.1]
  -- far to the left of the line
  have far : ∀ᶠ r in atBot, r ∈ A ∧ r ∉ B ∧ b r ≠ f σ := by
    filter_upwards [hb.lo.eventually (eventually_lt_atBot (min m (f σ).re))] with r hr
    have hr' : (b r).re < min m (f σ).re := hr
    have ne : b r ≠ f σ := fun e => by
      rw [e] at hr'; exact absurd (hr'.trans_le (min_le_right _ _)) (lt_irrefl _)
    have nB : r ∉ B := by
      intro H
      have nK : b r ∈ K2ᶜ := by
        rintro (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
        · have := hm1 x hx
          rw [e] at this
          exact absurd (hr'.trans_le (min_le_left _ _)) (not_lt.2 this)
        · have := hm2 y hy
          rw [e] at this
          exact absurd (hr'.trans_le (min_le_left _ _)) (not_lt.2 this)
      exact absurd (H (b r) (JoinedIn.refl nK)) (not_le.2 (hr'.trans_le (min_le_left _ _)))
    rcases side r ne with h | h
    · exact ⟨h.1, nB, ne⟩
    · exact absurd h.1 nB
  have farR : ∀ᶠ r in atTop, r ∈ B := by
    filter_upwards [hb.hi.eventually (eventually_gt_atTop M)] with r hr
    have hr' : M < (b r).re := hr
    have nA : r ∉ A := by
      intro H
      have nK : b r ∈ K1ᶜ := by
        rintro (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
        · have := hM1 x hx
          rw [e] at this
          exact absurd hr' (not_lt.2 this)
        · have := hM2 y hy
          rw [e] at this
          exact absurd hr' (not_lt.2 this)
      exact absurd (H (b r) (JoinedIn.refl nK)) (not_le.2 hr')
    exact (cover r).resolve_left nA
  have hit : ∃ r, b r = f σ := by
    by_contra! none
    obtain ⟨a, ha⟩ := far.exists
    obtain ⟨c, hc⟩ := farR.exists
    obtain ⟨r, -, rA, rB⟩ := isPreconnected_closed_iff.1 isPreconnected_univ A B Ac Bc (fun r _ => cover r)
      ⟨a, trivial, ha.1⟩ ⟨c, trivial, hc⟩
    rcases side r (none r) with h | h
    exacts [h.2 rB, h.2 rA]
  obtain ⟨r₁, hr₁⟩ := hit
  refine ⟨r₁, M, hr₁, fun r hr => ?_⟩
  rcases eq_or_lt_of_le hr with e | hlt
  · intro w hw
    refine absurd (show b r ∈ K1 from ?_) hw.source_mem
    rw [e, hr₁]
    exact Or.inl ⟨σ, self_mem_Iic, rfl⟩
  have ne : ∀ s < r₁, b s ≠ f σ := fun s hs e => hs.ne (hb.inj (e.trans hr₁.symm))
  have : Iio r₁ ⊆ A := by
    intro s hs
    by_contra hn
    have sB : s ∈ B := (cover s).resolve_left hn
    obtain ⟨a, ha, a1⟩ := (far.and (eventually_lt_atBot r₁)).exists
    obtain ⟨t, t1, tA, tB⟩ := isPreconnected_closed_iff.1 isPreconnected_Iio A B Ac Bc (fun r _ => cover r)
      ⟨a, a1, ha.1⟩ ⟨s, hs, sB⟩
    rcases side t (ne t t1) with h | h
    exacts [h.2 tB, h.2 tA]
  exact this hlt

/-- A point whose logarithm cannot be taken far to the right, off a set whose image lies in `T`, is in the filling
of `T`. -/
theorem po_mem_fill {T : Set Sph} (hT : IsClosed T) (h0 : pt 0 ∈ T) {K : Set ℂ} (hK : ∀ w ∈ K, pt (Complex.exp w) ∈ T)
    {z : ℂ} {M : ℝ} (h : ∀ w, JoinedIn Kᶜ z w → w.re ≤ M) :
    pt (Complex.exp z) ∈ (connectedComponentIn Tᶜ pole)ᶜ := by
  intro hc
  have hzT : pt (Complex.exp z) ∉ T := connectedComponentIn_subset _ _ hc
  set E : Set ℂ := (fun w => (pt (Complex.exp w) : Sph)) ⁻¹' Tᶜ with hE
  have Eo : IsOpen E := hT.isOpen_compl.preimage (OnePoint.continuous_coe.comp Complex.continuous_exp)
  have zE : z ∈ E := hzT
  set V := connectedComponentIn E z with hV
  have Vo : IsOpen V := Eo.connectedComponentIn
  have zV : z ∈ V := mem_connectedComponentIn zE
  have VE : V ⊆ E := connectedComponentIn_subset _ _
  have Vp : IsPathConnected V :=
    Vo.isConnected_iff_isPathConnected.1 ⟨⟨z, zV⟩, isPreconnected_connectedComponentIn⟩
  have Vre : ∀ w ∈ V, w.re ≤ M := fun w hw =>
    h w ((Vp.joinedIn z zV w hw).mono fun a ha haK => VE ha (hK a haK))
  set W := Complex.exp '' V with hW
  have Wo : IsOpen W := Complex.isOpenMap_exp V Vo
  have Wc : closure W ⊆ closedBall 0 (Real.exp M) := by
    refine closure_minimal ?_ isClosed_closedBall
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    exact Real.exp_le_exp.2 (Vre w hw)
  have cl : ∀ w ∈ closure W, pt w ∉ T → w ∈ W := by
    intro w hw hwT
    have w0 : w ≠ 0 := fun e => hwT (e ▸ h0)
    have wn : 0 < ‖w‖ := norm_pos_iff.2 w0
    obtain ⟨r, rp, hr⟩ := Metric.isOpen_iff.1 (hT.isOpen_compl.preimage OnePoint.continuous_coe) w hwT
    set ρ := min r (‖w‖ / 4) with hρ
    have ρp : 0 < ρ := lt_min rp (by positivity)
    obtain ⟨y, yb, v, vV, rfl⟩ := mem_closure_iff.1 hw _ isOpen_ball (mem_ball_self (x := w) ρp)
    have vn : 3 * ‖w‖ / 4 ≤ ‖Complex.exp v‖ := by
      have h1 : ‖Complex.exp v - w‖ < ‖w‖ / 4 := by
        rw [← dist_eq_norm]
        exact lt_of_lt_of_le yb (min_le_right _ _)
      have h2 := norm_sub_norm_le w (Complex.exp v)
      rw [norm_sub_rev] at h2
      linarith
    have slit : ∀ a ∈ ball w ρ, a / Complex.exp v ∈ Complex.slitPlane := by
      intro a ha
      refine Complex.ball_one_subset_slitPlane ?_
      have h1 : ‖a - Complex.exp v‖ < ‖w‖ / 2 := by
        have a1 : dist a w < ‖w‖ / 4 := lt_of_lt_of_le ha (min_le_right _ _)
        have a2 : dist (Complex.exp v) w < ‖w‖ / 4 := lt_of_lt_of_le yb (min_le_right _ _)
        rw [← dist_eq_norm]
        linarith [dist_triangle_right a (Complex.exp v) w]
      rw [mem_ball, dist_eq_norm, div_sub_one (Complex.exp_ne_zero v), norm_div,
        div_lt_one (norm_pos_iff.2 (Complex.exp_ne_zero v))]
      linarith
    set L : ℂ → ℂ := fun a => v + Complex.log (a / Complex.exp v) with hL
    have Lc : ContinuousOn L (ball w ρ) := by
      intro a ha
      have q : ContinuousAt (fun b : ℂ => b / Complex.exp v) a := continuousAt_id.div_const _
      exact (continuousAt_const.add (ContinuousAt.comp (g := Complex.log) (f := fun b : ℂ => b / Complex.exp v)
        (x := a) (continuousAt_clog (slit a ha)) q)).continuousWithinAt
    have ex : ∀ a ∈ ball w ρ, Complex.exp (L a) = a := by
      intro a ha
      have ne : a / Complex.exp v ≠ 0 := Complex.slitPlane_ne_zero (slit a ha)
      simp only [hL, Complex.exp_add, Complex.exp_log ne]
      rw [mul_div_cancel₀ _ (Complex.exp_ne_zero v)]
    have Lv : L (Complex.exp v) = v := by
      simp only [hL, div_self (Complex.exp_ne_zero v), Complex.log_one, add_zero]
    have LE : L '' ball w ρ ⊆ E := by
      rintro _ ⟨a, ha, rfl⟩
      show pt (Complex.exp (L a)) ∈ Tᶜ
      rw [ex a ha]
      exact hr (ball_subset_ball (min_le_left _ _) ha)
    have LV : L '' ball w ρ ⊆ V := by
      rw [hV, connectedComponentIn_eq vV]
      exact ((convex_ball w ρ).isPreconnected.image _ Lc).subset_connectedComponentIn ⟨_, yb, Lv⟩ LE
    exact ⟨L w, LV ⟨w, mem_ball_self ρp, rfl⟩, ex w (mem_ball_self ρp)⟩
  set U : Set Sph := pt '' W with hU
  have Uo : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap W Wo
  have Ucl : closure U ⊆ pt '' closure W := by
    refine closure_minimal (image_mono subset_closure) ?_
    exact (((isCompact_closedBall (0 : ℂ) (Real.exp M)).of_isClosed_subset isClosed_closure Wc).image
      OnePoint.continuous_coe).isClosed
  have sub : connectedComponentIn Tᶜ pole ⊆ U := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset Uo
      ⟨pt (Complex.exp z), hc, _, ⟨z, zV, rfl⟩, rfl⟩ ?_
    rintro y ⟨yc, yT⟩
    obtain ⟨w, hw, rfl⟩ := Ucl yc
    exact ⟨w, cl w hw (connectedComponentIn_subset _ _ yT), rfl⟩
  have pm : pole ∈ connectedComponentIn Tᶜ pole := by
    refine mem_connectedComponentIn fun hp => ?_
    rw [connectedComponentIn, dif_neg (show pole ∉ Tᶜ from fun h => h hp)] at hc
    exact hc
  obtain ⟨w, -, e⟩ := sub pm
  exact OnePoint.coe_ne_infty w e

end IGBlueprint.Lib.N29_5Fin

/-! ### The ends of the crossings (for `paths_outside`) -/

namespace IGBlueprint.PathsOut
open Set Filter Topology Metric IGBlueprint.AnnularCut

theorem log_spec (I : AnnularCut) (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) :
    I.diskLog w ∈ D ∧ I.outer.diskChart (pt (I.diskLog w)) = I.logPoint w := by
  have hchart : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
  have hmap : Extended I.map (pt '' ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨-, -, hbij, -, -⟩ := hchart.1
  obtain ⟨-, -, hbij', -, -⟩ := hmap.1
  have hpole : pole ∉ I.outer.region := by
    intro h
    have h1 := connectedComponentIn_subset _ _ h
    refine h1 (Or.inl ?_)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hI.1.1⟩
  have hring : Complex.exp (w - (I.modulus : ℂ)) ∈ ring I.modulus := by
    have h : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h]; exact Real.exp_lt_one_iff.2 (by linarith [hw.2])
  have hx : I.logPoint w ∈ I.outer.region := (hbij'.mapsTo ⟨_, hring, rfl⟩ : I.logPoint w ∈ I.region).1
  have hv : pt (value (I.logPoint w)) = I.logPoint w := by
    have : I.logPoint w ≠ pole := fun h => hpole (h ▸ hx)
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 this
    rw [← ha]; rfl
  have hex : ∃ p, p ∈ disc ∧ I.outer.diskChart p = I.logPoint w := by
    obtain ⟨p, hp, h⟩ := hbij.surjOn hx
    exact ⟨p, hp, h⟩
  have hsp := Classical.epsilon_spec hex
  set p := Classical.epsilon (fun p => p ∈ disc ∧ I.outer.diskChart p = I.logPoint w) with hp
  obtain ⟨v, vD, hvp⟩ := hsp.1
  have h2 : I.diskLog w = v := by
    show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = v
    rw [hv]
    show value p = v
    rw [← hvp]; rfl
  rw [h2]
  exact ⟨vD, by rw [hvp]; exact hsp.2⟩

/-- The point of the outer edge at height `y` is the point of the outer chart at the angle of that height. -/
theorem edge_point (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    I.logPoint ((I.modulus : ℂ) + y * Complex.I) = I.outer.diskChart (pt (cis (I.edgeAngle y))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨-, -, g, hg, -, hgz, hgr, -⟩ := edge_local I hI y
  set r := min I.modulus 1 with hr
  have rp : 0 < r := lt_min hm one_pos
  have hfits := hI.2.2.2.2.2.2.2.2
  have hζ : ∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w :=
    (Classical.epsilon_spec (exists_strip_log I hm (diskLog_facts I hI).1
      (fun w hw => ((diskLog_facts I hI).2.1 w hw).2) hfits.1)).2.1
  set z : ℝ → ℂ := fun ε => (y : ℂ) + ε * Complex.I with hz
  set w : ℝ → ℂ := fun ε => (I.modulus : ℂ) + Complex.I * z ε with hw
  have zc : Continuous z := by fun_prop
  have wc : Continuous w := by fun_prop
  have z0 : z 0 = y := by simp [hz]
  have w0 : w 0 = (I.modulus : ℂ) + y * Complex.I := by
    simp only [hw, z0, mul_comm]
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ε ∈ ball (y : ℂ) r ∧ 0 < (z ε).im ∧ w ε ∈ I.openStrip := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds rp)] with ε (e0 : 0 < ε) (e1 : ε < r)
    refine ⟨?_, by simpa [hz] using e0, ?_⟩
    · rw [mem_ball, dist_eq_norm, hz]
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos e0]
      exact e1
    · have re : (w ε).re = I.modulus - ε := by simp [hw, hz, sub_eq_add_neg]
      have := e1.trans_le (min_le_left _ _)
      exact ⟨by rw [re]; linarith, by rw [re]; linarith⟩
  have lim1 : Tendsto (fun ε => I.diskLift (w ε)) (𝓝[>] 0) (𝓝 (Complex.I * (I.edgeAngle y : ℂ))) := by
    have gc : ContinuousAt g (y : ℂ) := hg.continuousOn.continuousAt (ball_mem_nhds _ rp)
    have gy : g (y : ℂ) = (I.edgeAngle y : ℂ) := hgr y ⟨by linarith, by linarith⟩
    have t : Tendsto (fun ε => Complex.I * g (z ε)) (𝓝[>] 0) (𝓝 (Complex.I * (I.edgeAngle y : ℂ))) := by
      have c : Tendsto z (𝓝[>] 0) (𝓝 (y : ℂ)) := z0 ▸ (zc.tendsto 0).mono_left nhdsWithin_le_nhds
      rw [← gy]
      exact (gc.tendsto.comp c).const_mul _
    refine t.congr' (ev.mono fun ε h => ?_)
    exact (hgz _ h.1 h.2.1).1.symm
  have lim2 : Tendsto (fun ε => I.diskLog (w ε)) (𝓝[>] 0) (𝓝 (cis (I.edgeAngle y))) := by
    have e : cis (I.edgeAngle y) = Complex.exp (Complex.I * (I.edgeAngle y : ℂ)) := by
      rw [cis, mul_comm]
    rw [e]
    exact ((Complex.continuous_exp.tendsto _).comp lim1).congr' (ev.mono fun ε h => hζ _ h.2.2)
  have dD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (pt (I.diskLog (w ε)) : Sph) ∈ disc :=
    ev.mono fun ε h => ⟨_, (log_spec I hI h.2.2).1, rfl⟩
  have pl : Tendsto (fun ε => (pt (I.diskLog (w ε)) : Sph)) (𝓝[>] 0) (𝓝 (pt (cis (I.edgeAngle y)))) :=
    (OnePoint.continuous_coe.tendsto _).comp lim2
  have cl : (pt (cis (I.edgeAngle y)) : Sph) ∈ closure disc := mem_closure_of_tendsto pl dD
  have lim3 : Tendsto (fun ε => I.outer.diskChart (pt (I.diskLog (w ε)))) (𝓝[>] 0)
      (𝓝 (I.outer.diskChart (pt (cis (I.edgeAngle y))))) := by
    have c : ContinuousOn I.outer.diskChart (closure disc) := hI.1.2.2.2.1.2
    exact (c _ cl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨pl, dD.mono fun ε h => subset_closure h⟩)
  have lim4 : Tendsto (fun ε => I.logPoint (w ε)) (𝓝[>] 0) (𝓝 (I.logPoint ((I.modulus : ℂ) + y * Complex.I))) := by
    have ext : ContinuousOn I.map (closure (pt '' ring I.modulus)) := hI.2.2.2.2.1.2
    set e : ℝ → Sph := fun ε => pt (Complex.exp (w ε - (I.modulus : ℂ))) with he
    have ec : Continuous e := OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (wc.sub continuous_const))
    have inR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), e ε ∈ pt '' ring I.modulus := ev.mono fun ε h => by
      have n : ‖Complex.exp (w ε - (I.modulus : ℂ))‖ = Real.exp ((w ε).re - I.modulus) := by
        rw [Complex.norm_exp]; simp
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [n]; exact Real.exp_lt_exp.2 (by linarith [h.2.2.1])
      · rw [n]; exact Real.exp_lt_one_iff.2 (by linarith [h.2.2.2])
    have el : Tendsto e (𝓝[>] 0) (𝓝 (e 0)) := (ec.tendsto 0).mono_left nhdsWithin_le_nhds
    have c0 : e 0 ∈ closure (pt '' ring I.modulus) := mem_closure_of_tendsto el inR
    have := (ext _ c0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨el, inR.mono fun ε h => subset_closure h⟩)
    have e0 : I.map (e 0) = I.logPoint ((I.modulus : ℂ) + y * Complex.I) := by
      show I.map (pt (Complex.exp (w 0 - (I.modulus : ℂ)))) = _
      rw [w0]; rfl
    rw [e0] at this
    exact this
  exact tendsto_nhds_unique lim4 (lim3.congr' (ev.mono fun ε h => (log_spec I hI h.2.2).2))

theorem mem_of_Ioo {S : Set ℝ} {mid θ : ℝ}
    (h : θ ∈ Ioo (sInf {y | y ≤ mid ∧ Icc y mid ⊆ S}) (sSup {y | mid ≤ y ∧ Icc mid y ⊆ S})) : θ ∈ S := by
  by_cases hm : mid ∈ S
  · rcases le_total θ mid with c | c
    · have ne : {y | y ≤ mid ∧ Icc y mid ⊆ S}.Nonempty :=
        ⟨mid, le_rfl, by rw [Icc_self]; exact singleton_subset_iff.2 hm⟩
      obtain ⟨y, hy, lt⟩ := exists_lt_of_csInf_lt ne h.1
      exact hy.2 ⟨lt.le, c⟩
    · have ne : {y | mid ≤ y ∧ Icc mid y ⊆ S}.Nonempty :=
        ⟨mid, le_rfl, by rw [Icc_self]; exact singleton_subset_iff.2 hm⟩
      obtain ⟨y, hy, lt⟩ := exists_lt_of_lt_csSup ne h.2
      exact hy.2 ⟨c, lt.le⟩
  · have e1 : {y | y ≤ mid ∧ Icc y mid ⊆ S} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hm (hy.2 ⟨hy.1, le_rfl⟩)
    have e2 : {y | mid ≤ y ∧ Icc mid y ⊆ S} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hm (hy.2 ⟨le_rfl, hy.1⟩)
    rw [e1, e2, Real.sInf_empty, Real.sSup_empty] at h
    exact absurd (h.1.trans h.2) (lt_irrefl _)

theorem part_at (c : Curve) {s : ℝ} (hs : s ∈ unitInterval) {u : ℝ} (hu : u ∈ unitInterval) :
    (c.part 0 s).run u = c.run (s * u) := by
  have h1 := IGBlueprint.Lib.N1_2.run_eq_rep (c.part 0 s) ⟨u, hu⟩
  have h2 := IGBlueprint.Lib.N1_2.run_eq_rep c (IGBlueprint.Lib.N1_1.scaleI ⟨s, hs⟩ ⟨u, hu⟩)
  rw [IGBlueprint.Lib.N1_1.rep_part c hs] at h1
  exact h1.trans h2.symm

/-- The stub is an initial part of the path. -/
theorem prefix_part {A : Curve} (hA : stubGeometry A) (s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ A.part 0 c = orderedPrefix A s := by
  obtain ⟨-, -, -, hmono, -⟩ := hA
  set e := coordinateRay A with he
  have le1 : ∀ t, e.capTime A t ∈ Icc (0 : ℝ) 1 := by
    intro t
    refine ⟨Real.sInf_nonneg fun x hx => hx.1.1, ?_⟩
    rcases eq_empty_or_nonempty {x ∈ unitInterval | A.part 0 x = e.prefixTo t} with h | ⟨x, hx⟩
    · rw [PlaneRay.capTime, h, Real.sInf_empty]; exact zero_le_one
    · exact csInf_le_of_le ⟨0, fun y hy => hy.1.1⟩ hx hx.1.2
  have pos : 0 < e.capTime A s := (le1 (s - 1)).1.trans_lt (hmono (by linarith))
  have lt1 : e.capTime A s < 1 := (hmono (lt_add_one s)).trans_le (le1 _).2
  have ne : {x ∈ unitInterval | A.part 0 x = e.prefixTo s}.Nonempty := by
    rcases eq_empty_or_nonempty {x ∈ unitInterval | A.part 0 x = e.prefixTo s} with h | h
    · rw [PlaneRay.capTime, h, Real.sInf_empty] at pos
      exact absurd pos (lt_irrefl _)
    · exact h
  obtain ⟨c, hc, c1⟩ := exists_lt_of_csInf_lt ne lt1
  have : e.capTime A s ≤ c := csInf_le ⟨0, fun y hy => hy.1.1⟩ hc
  exact ⟨c, pos.trans_le this, c1, hc.2⟩

/-- A path which reaches `p` while staying in `F` stays in `F` up to its first hit of `p`. -/
theorem reach (B : Curve) {p : Sph} {F : Set Sph} {t₁ : ℝ} (ht : t₁ ∈ unitInterval) (hp : B.run t₁ = p)
    (hF : ∀ t ∈ Icc (0 : ℝ) t₁, B.run t ∈ F) :
    B.run (B.firstTime {p}) = p ∧ (B.through {B.run (B.firstTime {p})}).trace ⊆ F := by
  obtain ⟨t0I, t0p⟩ := IGBlueprint.Lib.N17_2Step.firstTime_spec (c := B) (z := p) ⟨t₁, ht, hp⟩
  have le : B.firstTime {p} ≤ t₁ :=
    csInf_le ⟨0, fun y hy => by
      rcases hy with rfl | hy
      exacts [zero_le_one, hy.1.1]⟩ (mem_insert_of_mem _ ⟨ht, hp⟩)
  refine ⟨t0p, ?_⟩
  rw [t0p]
  rintro _ ⟨u, hu, rfl⟩
  show (B.part 0 (B.firstTime {p})).run u ∈ F
  rw [part_at B t0I hu]
  exact hF _ ⟨mul_nonneg t0I.1 hu.1, (mul_le_of_le_one_right t0I.1 hu.2).trans le⟩

end IGBlueprint.PathsOut

namespace IGBlueprint.E3

open AnnularCut

/-! ### F0: from the source to the law of what is seen -/

/-- What holds at almost every sample holds almost everywhere for the law of its image, measurable or not, when the
source is standard Borel and the target is countably separated (compact sets of the source have compact images). -/
theorem ae_map_of_ae_image {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Y) (hf : AEMeasurable f μ)
    (Q : Y → Prop) (h : ∀ᵐ ω ∂μ, Q (f ω)) : ∀ᵐ y ∂(μ.map f), Q y := by
  obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have h' : ∀ᵐ ω ∂μ, Q (hf.mk f ω) := by
    filter_upwards [h, hf.ae_eq_mk] with ω a b using b ▸ a
  rw [Measure.map_congr hf.ae_eq_mk]
  set F := hf.mk f with hFdef
  have hF : Measurable F := hf.measurable_mk
  obtain ⟨B, Bsub, Bm, Bae⟩ : ∃ B ⊆ {ω | Q (F ω)}, MeasurableSet B ∧ μ Bᶜ = 0 := by
    refine ⟨(toMeasurable μ {ω | ¬ Q (F ω)})ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · intro ω hω
      by_contra hn
      exact hω (subset_toMeasurable _ _ hn)
    · rw [compl_compl, measure_toMeasurable]
      exact ae_iff.1 h'
  letI := upgradeStandardBorel Ω
  have polt : PolishSpace Ω := inferInstance
  have bort : BorelSpace Ω := inferInstance
  obtain ⟨t', le, cont, pol⟩ := (gm.comp hF).exists_continuous
  have bor : @BorelSpace Ω t' _ := by
    refine @BorelSpace.mk Ω t' _ ?_
    rw [MeasureTheory.borel_eq_borel_of_le pol polt le]
    exact bort.measurable_eq
  have key : ∀ n : ℕ, ∃ K ⊆ B, @IsCompact Ω t' K ∧ MeasurableSet K ∧ μ (B \ K) ≤ ((n : ENNReal) + 1)⁻¹ := by
    intro n
    letI := t'
    haveI := pol
    haveI := bor
    obtain ⟨K, KB, Kc, lt⟩ := Bm.exists_isCompact_lt_add (measure_ne_top μ B)
      (ε := ((n : ENNReal) + 1)⁻¹) (ENNReal.inv_ne_zero.2 (by simp))
    have Km : MeasurableSet K := Kc.isClosed.measurableSet
    refine ⟨K, KB, Kc, Km, ?_⟩
    rw [measure_diff KB Km.nullMeasurableSet (measure_ne_top μ K)]
    exact tsub_le_iff_left.2 lt.le
  choose K KB Kc Km small using key
  set M : Set Y := ⋃ n, g ⁻¹' ((g ∘ F) '' K n) with hM
  have Mm : MeasurableSet M :=
    MeasurableSet.iUnion fun n => gm (@IsCompact.isClosed _ _ _ _ (@IsCompact.image Ω _ t' _ _ _ (Kc n) cont)).measurableSet
  have Msub : M ⊆ {y | Q y} := by
    intro y hy
    obtain ⟨n, ω, hω, e⟩ := mem_iUnion.1 hy
    have : F ω = y := gi e
    exact this ▸ Bsub (KB n hω)
  have null : μ (B \ F ⁻¹' M) = 0 := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) zero_le
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    have sub : B \ F ⁻¹' M ⊆ B \ K n := by
      refine diff_subset_diff_right fun ω hω => ?_
      exact mem_iUnion.2 ⟨n, ω, hω, rfl⟩
    refine (measure_mono sub).trans ((small n).trans (le_trans ?_ hn.le))
    exact ENNReal.inv_le_inv.2 le_self_add
  have : (μ.map F) Mᶜ = 0 := by
    rw [Measure.map_apply hF Mm.compl]
    refine measure_mono_null (t := Bᶜ ∪ (B \ F ⁻¹' M)) (fun ω hω => ?_) (measure_union_null Bae null)
    by_cases hb : ω ∈ B
    · exact Or.inr ⟨hb, hω⟩
    · exact Or.inl hb
  exact ae_iff.2 (measure_mono_null (fun y hy hyM => hy (Msub hyM)) this)

theorem separated_of_injective {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountablySeparated β] (f : α → β) (hf : Measurable f) (hi : Function.Injective f) :
    MeasurableSpace.CountablySeparated α := by
  obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated β
  refine ⟨⟨range fun n : ℕ => (g ∘ f) ⁻¹' {b | b n = true}, countable_range _, ?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact (gm.comp hf) ((measurableSet_singleton true).preimage (measurable_pi_apply n))
  · intro x _ y _ h
    refine hi (gi (funext fun n => ?_))
    have := h _ ⟨n, rfl⟩
    exact Bool.eq_iff_iff.2 this

theorem separated_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ha : MeasurableSpace.CountablySeparated α) (hb : MeasurableSpace.CountablySeparated β) :
    MeasurableSpace.CountablySeparated (α × β) := by
  obtain ⟨f, fm, fi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated α
  obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated β
  exact separated_of_injective (fun x : α × β => (f x.1, g x.2))
    ((fm.comp measurable_fst).prodMk (gm.comp measurable_snd)) (fi.prodMap gi)

theorem separated_marks : MeasurableSpace.CountablySeparated Marks := by
  have r : MeasurableSpace.CountablySeparated (ℝ × ℝ) := inferInstance
  have opt : MeasurableSpace.CountablySeparated (Option (ℝ × ℝ)) := by
    obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℝ × ℝ)
    refine ⟨⟨insert {none} (range fun n : ℕ => some '' (g ⁻¹' {b | b n = true})), (countable_range _).insert _,
      ?_, ?_⟩⟩
    · rintro s (rfl | ⟨n, rfl⟩)
      · exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
      · refine MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _ ⟨_, ?_, rfl⟩)
        exact gm ((measurableSet_singleton true).preimage (measurable_pi_apply n))
    · intro x _ y _ h
      have h0 := h {none} (mem_insert _ _)
      cases x with
      | none => exact (h0.1 rfl).symm
      | some a =>
        cases y with
        | none => exact h0.2 rfl
        | some b =>
          refine congrArg some (gi (funext fun n => ?_))
          have := h _ (mem_insert_of_mem _ ⟨n, rfl⟩)
          rw [(Option.some_injective _).mem_set_image, (Option.some_injective _).mem_set_image] at this
          exact Bool.eq_iff_iff.2 this
  obtain ⟨g, gm, gi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (Option (ℝ × ℝ))
  have mget : Measurable fun (l : List (ℝ × ℝ)) (i : ℕ) => l[i]? := comap_measurable _
  let F : List (ℝ × ℝ) → ℕ → (ℕ → Bool) := fun l i => g l[i]?
  have mF : Measurable F := measurable_pi_iff.2 fun i => gm.comp ((measurable_pi_apply i).comp mget)
  refine separated_of_injective F mF ?_
  intro a b h
  exact List.ext_getElem? fun i => gi (congrFun h i)

theorem separated_observation : MeasurableSpace.CountablySeparated OuterObservation := by
  have c : MeasurableSpace.CountablySeparated Curve := inferInstance
  have m : MeasurableSpace.CountablySeparated Marks := separated_marks
  have a : MeasurableSpace.CountablySeparated (Bool → ℝ × ℝ) := inferInstance
  have z : MeasurableSpace.CountablySeparated (Bool → ℤ) := inferInstance
  have w : MeasurableSpace.CountablySeparated (Bool → ℂ) := inferInstance
  have q : MeasurableSpace.CountablySeparated (Bool → ℂ × ℝ) := inferInstance
  have all := separated_prod (separated_prod c c) (separated_prod a (separated_prod m
    (separated_prod z (separated_prod w q))))
  refine @separated_of_injective _ _ _ _ all (fun M : OuterObservation =>
    (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) (comap_measurable _) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem separated_cut : MeasurableSpace.CountablySeparated AnnularCut := by
  have c : MeasurableSpace.CountablySeparated Curve := inferInstance
  have r : MeasurableSpace.CountablySeparated ℝ := inferInstance
  have all := separated_prod separated_observation (separated_prod c (separated_prod r
    (separated_prod r (separated_prod r r))))
  refine @separated_of_injective _ _ _ _ all (fun I : AnnularCut =>
    (I.outer, I.stub, I.time, I.modulus, I.driver, I.force)) (comap_measurable _) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  subst h1 h2 h3 h4 h5 h6
  rfl

theorem separated_seen : MeasurableSpace.CountablySeparated Seen := by
  have c : MeasurableSpace.CountablySeparated Curve := inferInstance
  exact separated_prod separated_cut (separated_prod c c)

/-- A successful trial carries a marked and separated cut. -/
theorem cut_of_test {e : Exp} (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ)
    (h : (trialMap e δ u D x γ v).test = true) :
    (trialMap e δ u D x γ v).data.marked ∧ (trialMap e δ u D x γ v).data.separated := by
  have s : Succeeds e δ u D x γ := (trial_test _ _ _ _ _ _).1 h
  have e1 : trialMap e δ u D x γ v =
      goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos s]
  have deep : DeepCut u D (obs e δ x γ) x (cutLevel u D (obs e δ x γ)) := s.2
  obtain ⟨-, ⟨-, -, ex, -, -⟩, -⟩ := deep
  have c := Classical.epsilon_spec ex
  rw [e1]
  exact ⟨c.2.2.2.1, c.2.2.2.2.1⟩

/-- A full path which is `through` to the start of its crossing, then the crossing, then a piece of its outer line, meets
a region missed by the first and the last part exactly in the crossing. -/
theorem region_trace (X A L : Curve) (R : Set Sph)
    (hafter : A.join (L.between A.finish pole) = X.after (X.through {A.start}))
    (hinc : A.finish ∈ L.trace) (hL : Disjoint L.trace R) (hfirst : Disjoint (X.through {A.start}).trace R) :
    R ∩ X.trace = R ∩ A.trace := by
  have mem : ∀ (c : Curve) (E : Set Sph), c.firstTime E ∈ unitInterval := by
    intro c E
    have low : ∀ t ∈ insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ E}, 0 ≤ t := by
      rintro t (rfl | ht)
      · exact zero_le_one
      · exact ht.1.1
    exact ⟨le_csInf (insert_nonempty _ _) low, csInf_le ⟨0, low⟩ (mem_insert _ _)⟩
  have sub : (L.between A.finish pole).trace ⊆ L.trace := by
    have hc : ContinuousOn (fun s => L.run (L.firstTime {A.finish} +
        (L.firstTime {pole} - L.firstTime {A.finish}) * s)) unitInterval :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run L).comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    unfold Curve.between Curve.part
    rw [IGBlueprint.Lib.N5_2.trace_ofFun hc]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have a := mem L {A.finish}
    have b := mem L {pole}
    have := (convex_Icc (0 : ℝ) 1) a b (sub_nonneg.2 hs.2) hs.1 (by ring)
    simp only [smul_eq_mul] at this
    convert this using 1
    ring
  have start : (L.between A.finish pole).start = A.finish := by
    show (L.part (L.firstTime {A.finish}) (L.firstTime {pole})).start = A.finish
    rw [IGBlueprint.Lib.N1_1J.part_start]
    exact (IGBlueprint.Lib.N17_2Step.firstTime_spec hinc).2
  have ex : ∃ c : Curve, ∃ t ∈ unitInterval, X.part 0 t = X.through {A.start} ∧ X.part t 1 = c :=
    ⟨_, X.firstTime {A.start}, mem X _, rfl, rfl⟩
  obtain ⟨t, ht, h0, h1⟩ := Classical.epsilon_spec ex
  have h1' : X.part t 1 = A.join (L.between A.finish pole) := h1.trans hafter.symm
  have whole : X.trace = (X.through {A.start}).trace ∪ (A.trace ∪ (L.between A.finish pole).trace) := by
    rw [← IGBlueprint.Lib.N42_1JoinGeometry.trace_join start.symm, ← h1', ← h0,
      IGBlueprint.Lib.N15_1.trace_part X le_rfl ht.1 ht.2, IGBlueprint.Lib.N15_1.trace_part X ht.1 ht.2 le_rfl]
    show X.run '' Icc 0 1 = _
    rw [← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2]
  rw [whole, inter_union_distrib_left, inter_union_distrib_left, hfirst.symm.inter_eq, empty_union,
    (hL.symm.mono_right sub).inter_eq, union_empty]

/-- The chart of a marked cut is continuous along a crossing, so the mapped crossing has the image of its trace. -/
theorem trace_cross (I : AnnularCut) (hI : I.marked) (B : Curve) (hB : B.trace ⊆ closure I.strip)
    (hp : pole ∉ B.trace) : (B.map (I.logPoint ∘ value)).trace = (I.logPoint ∘ value) '' B.trace := by
  have ext : ContinuousOn I.map (closure (pt '' ring I.modulus)) := hI.2.2.2.2.1.2
  have back : ∀ z ∈ B.trace, z = pt (value z) := by
    intro z hz
    have : z ≠ pole := fun h => hp (h ▸ hz)
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 this
    rfl
  have strip : ∀ z ∈ B.trace, (value z).re ∈ Icc 0 I.modulus := by
    intro z hz
    have hz' := hB hz
    rw [back z hz] at hz'
    have emb : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
    have : value z ∈ closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
      rw [emb.closure_eq_preimage_closure_image]
      exact hz'
    have sub : closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} ⊆ {w : ℂ | w.re ∈ Icc 0 I.modulus} :=
      closure_minimal (fun w hw => Ioo_subset_Icc_self hw) (isClosed_Icc.preimage Complex.continuous_re)
    exact sub this
  have val : ContinuousOn value B.trace := by
    intro z hz
    have e := back z hz
    have : ContinuousAt value (pt (value z)) := by
      rw [show (pt (value z) : Sph) = ((value z : ℂ) : OnePoint ℂ) from rfl, OnePoint.continuousAt_coe]
      exact continuousAt_id
    rw [← e] at this
    exact this.continuousWithinAt
  have inner : ∀ w : ℂ, w.re ∈ Icc 0 I.modulus → pt (Complex.exp (w - (I.modulus : ℂ))) ∈ closure (pt '' ring I.modulus) := by
    intro w hw
    have m0 : 0 < I.modulus := hI.2.2.2.1
    have dense : w ∈ closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
      have : {w : ℂ | w.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
      rw [this, Complex.closure_preimage_re, closure_Ioo m0.ne]
      exact hw
    have c : Continuous fun w : ℂ => (pt (Complex.exp (w - (I.modulus : ℂ))) : Sph) :=
      OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
    refine map_mem_closure (f := fun w : ℂ => (pt (Complex.exp (w - (I.modulus : ℂ))) : Sph)) c dense
      fun v hv => ⟨_, ?_, rfl⟩
    have n : ‖Complex.exp (v - (I.modulus : ℂ))‖ = Real.exp (v.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [n]; exact Real.exp_lt_exp.2 (by linarith [hv.1])
    · rw [n, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [hv.2])
  have chart : ContinuousOn (I.logPoint ∘ value) B.trace := by
    have c : Continuous fun w : ℂ => (pt (Complex.exp (w - (I.modulus : ℂ))) : Sph) :=
      OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
    exact ext.comp (c.comp_continuousOn val) fun z hz => inner _ (strip z hz)
  have run : ContinuousOn ((I.logPoint ∘ value) ∘ B.run) unitInterval :=
    chart.comp (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn fun t ht => ⟨t, ht, rfl⟩
  show (Curve.ofFun _).trace = _
  rw [IGBlueprint.Lib.N5_2.trace_ofFun run, image_comp]
  rfl

/-- A successful trial carries a marked cut and a crossing pair for it. -/
theorem cross_of_test {e : Exp} (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ)
    (h : (trialMap e δ u D x γ v).test = true) :
    (trialMap e δ u D x γ v).data.marked ∧
      crossProp (trialMap e δ u D x γ v).data (trialMap e δ u D x γ v).full (trialMap e δ u D x γ v).crossing := by
  have s : Succeeds e δ u D x γ := (trial_test _ _ _ _ _ _).1 h
  have e1 : trialMap e δ u D x γ v =
      goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos s]
  have deep : DeepCut u D (obs e δ x γ) x (cutLevel u D (obs e δ x γ)) := s.2
  obtain ⟨-, ⟨-, -, ex, -, -⟩, -⟩ := deep
  have c := Classical.epsilon_spec ex
  rw [e1]
  exact ⟨c.2.2.2.1, Classical.epsilon_spec c.2.2.2.2.2.2⟩

/-- Open piece (geometry of a success): each crossing ends on its outer line, and each full path stays out of the region
until its crossing starts. -/
theorem paths_outside (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ)
    (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair)
    (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → ∀ j : Bool,
      let I := (S.trial δ u D ω).data
      let A := (pr (S.trial δ u D ω).crossing j).map (I.logPoint ∘ value)
      A.finish ∈ (pr I.outer.paths j).trace ∧
        Disjoint ((pr (S.trial δ u D ω).full j).through {A.start}).trace I.region := by
  have geomP : ∀ᵐ x ∂P, stubGeometry x.1 ∧ stubGeometry x.2 := by
    have := (IGBlueprint.n77_2 p P hp hP false).1
    exact this
  have geomJ : ∀ᵐ x ∂(S.μ.map S.X), stubGeometry x.1 ∧ stubGeometry x.2 := by
    rw [S.law, hJ]; exact geomP
  filter_upwards [ht J hJ e S, ae_of_ae_map S.hX geomJ] with ω hdec hgeom htest j
  have s : Succeeds e δ u D (S.X ω) (S.Γ ω) := (trial_test _ _ _ _ _ _).1 htest
  set x := S.X ω with hx
  set γ := S.Γ ω with hγ
  set o := obs e δ x γ with ho
  set s₀ : ℝ := u - (cutLevel u D o : ℝ) with hs₀
  have e1 : S.trial δ u D ω = goodTrial e δ (cut o x s₀) x γ (S.U ω) := by
    show trialMap e δ u D x γ (S.U ω) = _
    unfold trialMap; rw [dif_pos s]
  have deep : DeepCut u D o x (cutLevel u D o) := s.2
  obtain ⟨-, ⟨-, -, ex, -, -⟩, -⟩ := deep
  obtain ⟨hout, hstub, -, hI, -, hmark, hB⟩ := Classical.epsilon_spec ex
  have hc := Classical.epsilon_spec hB
  intro I A
  have eI : I = cut o x s₀ := by
    show (S.trial δ u D ω).data = _
    rw [e1]; rfl
  have eX : (S.trial δ u D ω).full = x := by rw [e1]; rfl
  have eC : (S.trial δ u D ω).crossing = Classical.epsilon (crossProp (cut o x s₀) x) := by rw [e1]; rfl
  set B := (S.trial δ u D ω).crossing with hBdef
  have hcross : crossProp I x B := by rw [eI, eC]; exact hc
  replace hout : I.outer = o := by rw [eI]; exact hout
  replace hstub : I.stub = orderedPrefix x.1 s₀ := by rw [eI]; exact hstub
  replace hI : I.marked := by rw [eI]; exact hI
  replace hmark : I.stubMark := by rw [eI]; exact hmark
  obtain ⟨⟨hord, r1, r2⟩, p1, p2, l1, l2, -, -⟩ := hcross
  have side := hord.1 j
  have side' : (pr B j).trace ⊆ closure I.strip := by
    cases j <;> exact side.2.2.2.1
  have nopole : pole ∉ (pr B j).trace := by
    cases j
    · exact p1
    · exact p2
  have recv : (pr B j).finish ∈ I.receive j := by
    cases j
    · exact r1
    · exact r2
  set start : Sph := if j then I.logPoint (I.force * Complex.I) else I.stub.finish with hstart
  have lc : A = (pr x j).part ((pr x j).firstTime {start}) ((pr x j).firstTime (frontier I.outer.region)) ∧
      (pr B j).start = I.start j := by
    cases j
    · exact l1
    · exact l2
  have Astart : A.start = (pr x j).run ((pr x j).firstTime {start}) := by
    rw [lc.1, IGBlueprint.Lib.N1_1J.part_start]
  have base : x ∈ {x : DirectedPair | x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧
      orderedLifts (liftA x) (liftB x) x} := ⟨s.1.1, s.1.2.1, s.1.2.2.1⟩
  obtain ⟨prop1, prop2, lifts⟩ := base
  constructor
  · -- the end of the crossing is on its outer line
    have cont : ContinuousOn ((I.logPoint ∘ value) ∘ (pr B j).run) unitInterval := by
      have ext : ContinuousOn I.map (closure (pt '' ring I.modulus)) := hI.2.2.2.2.1.2
      set C := pr B j
      have back : ∀ z ∈ C.trace, z = pt (value z) := by
        intro z hz
        have : z ≠ pole := fun h => nopole (h ▸ hz)
        obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 this
        rfl
      have val : ContinuousOn value C.trace := by
        intro z hz
        have e := back z hz
        have : ContinuousAt value (pt (value z)) := by
          rw [show (pt (value z) : Sph) = ((value z : ℂ) : OnePoint ℂ) from rfl, OnePoint.continuousAt_coe]
          exact continuousAt_id
        rw [← e] at this
        exact this.continuousWithinAt
      have inner : ∀ z ∈ C.trace, (pt (Complex.exp (value z - (I.modulus : ℂ))) : Sph)
          ∈ closure (pt '' ring I.modulus) := by
        intro z hz
        have hz' := side' hz
        rw [back z hz] at hz'
        have emb : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
        have mem : value z ∈ closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
          rw [emb.closure_eq_preimage_closure_image]
          exact hz'
        have c : Continuous fun w : ℂ => (pt (Complex.exp (w - (I.modulus : ℂ))) : Sph) :=
          OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
        refine map_mem_closure (f := fun w : ℂ => (pt (Complex.exp (w - (I.modulus : ℂ))) : Sph)) c mem
          fun v hv => ⟨_, ?_, rfl⟩
        have n : ‖Complex.exp (v - (I.modulus : ℂ))‖ = Real.exp (v.re - I.modulus) := by
          rw [Complex.norm_exp]; simp
        refine ⟨?_, ?_⟩
        · rw [n]; exact Real.exp_lt_exp.2 (by linarith [hv.1])
        · rw [n, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith [hv.2])
      have chart : ContinuousOn (I.logPoint ∘ value) C.trace := by
        have c : Continuous fun w : ℂ => (pt (Complex.exp (w - (I.modulus : ℂ))) : Sph) :=
          OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
        exact ext.comp (c.comp_continuousOn val) inner
      exact chart.comp (IGBlueprint.Lib.N17_2Window.continuous_run C).continuousOn fun t ht => ⟨t, ht, rfl⟩
    have Afin : A.finish = I.logPoint (value (pr B j).finish) :=
      IGBlueprint.Lib.N27_5.finish_ofFun' cont
    obtain ⟨⟨w, hw, hwz⟩, hang⟩ := recv
    have vz : value (pr B j).finish = w := by rw [← hwz]; rfl
    have ww : w = (I.modulus : ℂ) + (w.im : ℂ) * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w]
      rw [show w.re = I.modulus from hw]
    rw [vz] at hang
    rw [Afin, vz]
    set y := w.im with hy
    rw [ww, IGBlueprint.PathsOut.edge_point I hI y]
    -- the angle lies in the receiver
    have base : Base e x γ := s.1
    set m : Curve × Curve := (line e x γ false, line e x γ true) with hmdef
    have dm : δ e m = Datum.trueDec p e m := hdec base
    have hrec : I.outer.receivers j
        = Ioo (Datum.receiverEnds e m j).1 (Datum.receiverEnds e m j).2 := by
      rw [hout]
      show Ioo (((δ e m).1) j).1 (((δ e m).1) j).2 = _
      rw [dm]; rfl
    rw [hrec] at hang
    have mem := IGBlueprint.PathsOut.mem_of_Ioo (mid := Datum.midAngle e m j)
      (S := Datum.receiverSet e m j) hang
    have img := mem.1
    have per : cis (I.edgeAngle y - fullTurn * I.outer.offsets j) = cis (I.edgeAngle y) := by
      have : (I.edgeAngle y - fullTurn * I.outer.offsets j : ℂ)
          = I.edgeAngle y - (I.outer.offsets j : ℂ) * fullTurn := by ring
      rw [cis, cis]
      push_cast
      rw [this, sub_mul, Complex.exp_sub,
        show ((I.outer.offsets j : ℂ) * (fullTurn : ℂ)) * Complex.I
          = (I.outer.offsets j : ℂ) * (2 * Real.pi * Complex.I) by
            unfold fullTurn; push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I, div_one]
    have edge_eq : Datum.edge e m (I.edgeAngle y - fullTurn * I.outer.offsets j)
        = I.outer.diskChart (pt (cis (I.edgeAngle y))) := by
      rw [hout] at per ⊢
      unfold Datum.edge
      rw [per]
      rfl
    have paths : pr I.outer.paths j = Datum.lineOf m j := by
      rw [hout]; cases j <;> rfl
    rw [paths, ← edge_eq]
    obtain ⟨t, -, ht⟩ := img
    rw [← ht]
    have any : ∀ (C : Curve) (t : ℝ), C.run t ∈ C.trace := by
      intro C t
      by_cases h : t ∈ unitInterval
      · exact ⟨t, h, rfl⟩
      rcases lt_or_ge t 0 with c | c
      · refine ⟨0, unitInterval.zero_mem, ?_⟩
        simp only [Curve.run, unitInterval.zero_mem, dif_pos, dif_neg h, if_pos c]
        rfl
      · refine ⟨1, unitInterval.one_mem, ?_⟩
        simp only [Curve.run, unitInterval.one_mem, dif_pos, dif_neg h, if_neg (not_lt.2 c)]
        rfl
    exact any _ _
  · -- the path up to the start of its crossing stays in the filled stub
    have key : ∃ t₁ ∈ unitInterval, (pr x j).run t₁ = start ∧ ∀ t ∈ Icc (0 : ℝ) t₁, (pr x j).run t ∈ I.fill := by
      obtain ⟨c, c0, c1, hcp⟩ := IGBlueprint.PathsOut.prefix_part hgeom.1 s₀
      have cI : c ∈ unitInterval := ⟨c0.le, c1.le⟩
      have stub_run : ∀ t ∈ unitInterval, I.stub.run t = x.1.run (c * t) := fun t ht => by
        rw [hstub, ← hcp, IGBlueprint.PathsOut.part_at x.1 cI ht]
      have inT : ∀ t ∈ Icc (0 : ℝ) c, x.1.run t ∈ I.stub.trace := by
        intro t ht
        have m : t / c ∈ unitInterval := ⟨div_nonneg ht.1 c0.le, (div_le_one c0).2 ht.2⟩
        refine ⟨_, m, ?_⟩
        rw [stub_run _ m, mul_div_cancel₀ _ c0.ne']
      have Tfill : I.stub.trace ⊆ I.fill := fun z hz hc => connectedComponentIn_subset _ _ hc hz
      have st1 : x.1.start = pt 0 := prop1.1
      have st2 : x.2.start = pt 0 := prop2.1
      have zeroT : pt 0 ∈ I.stub.trace := st1 ▸ inT 0 ⟨le_rfl, c0.le⟩
      cases j
      · have sf : start = x.1.run c := by
          show I.stub.finish = _
          rw [show I.stub.finish = I.stub.run 1 from rfl, stub_run 1 unitInterval.one_mem, mul_one]
        exact ⟨c, cI, sf.symm, fun t ht => Tfill (inT t ht)⟩
      have sf : start = I.logPoint (I.force * Complex.I) := rfl
      by_cases p0 : start = pt 0
      · refine ⟨0, unitInterval.zero_mem, st2.trans p0.symm, fun t ht => ?_⟩
        rw [le_antisymm ht.2 ht.1]
        show x.2.run 0 ∈ I.fill
        rw [show x.2.run 0 = pt 0 from st2]
        exact Tfill zeroT
      obtain ⟨m₁, m₂, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩, hne⟩ := hmark
      have turn := hI.2.2.2.2.2.2.1
      have fI1 : I.force ∈ Icc I.driver I.force := ⟨by linarith [turn.1], le_rfl⟩
      have fI2 : I.force ∈ Icc I.force (I.driver + fullTurn) := ⟨le_rfl, by linarith [turn.2]⟩
      obtain ⟨n1, q1⟩ := h1 _ fI1
      obtain ⟨n2, q2⟩ := h2 _ fI2
      set v₁ := m₁ I.force with hv₁
      set v₂ := m₂ I.force with hv₂
      have run1 : x.1.run (c * v₁) = start := by rw [← stub_run _ n1, ← q1, sf]
      have run2 : x.1.run (c * v₂) = start := by rw [← stub_run _ n2, ← q2, sf]
      have ne12 : v₁ ≠ v₂ := by
        intro h
        rcases hne with hne | hne
        · exact hne h
        refine p0 ?_
        rw [← run1, hne.1, mul_zero]
        exact st1
      have bounds : ∀ v ∈ Icc (0 : ℝ) 1, x.1.run (c * v) = start → c * v ∈ Ioc (0 : ℝ) c := by
        intro v hv h
        refine ⟨lt_of_le_of_ne (mul_nonneg c0.le hv.1) fun h0 => p0 ?_, mul_le_of_le_one_right c0.le hv.2⟩
        rw [← h, ← h0]; exact st1
      have u1 := bounds _ n1 run1
      have u2 := bounds _ n2 run2
      -- the two lifts
      have d0 : ∀ a : Passage, a.translate 0 = a := by
        intro a
        have : deck 0 ∘ a.pos = a.pos := by
          funext t; simp [deck]
        show { a with pos := deck 0 ∘ a.pos } = a
        rw [this]
      set a := liftA x with ha
      set b := liftB x with hbb
      have al : a.line := by
        exact lifts.1.1
      have bl : b.line := lifts.2.1.1
      have a1 : x.1 = Curve.ofFun (IGBlueprint.Lib.N77_4.proj a.pos) := by
        rw [← lifts.1.2, IGBlueprint.Lib.N77_4.map_expPacked al]
      have a2 : x.2 = Curve.ofFun (IGBlueprint.Lib.N77_4.proj b.pos) := by
        rw [← lifts.2.1.2, IGBlueprint.Lib.N77_4.map_expPacked bl]
      obtain ⟨ψ, ψc, ψi, ψr⟩ := IGBlueprint.Lib.N77_4.run_proj al a1
      obtain ⟨χ, χc, χi, χr⟩ := IGBlueprint.Lib.N77_4.run_proj bl a2
      have clock : ∀ t ∈ Ioc (0 : ℝ) c, ∃ v ∈ Ioo (0 : ℝ) 1, ψ v = t := by
        intro t ht
        obtain ⟨v, hv, rfl⟩ := ψc.surj ⟨ht.1.le, ht.2.trans c1.le⟩
        refine ⟨v, ⟨lt_of_le_of_ne hv.1 fun h => ?_, lt_of_le_of_ne hv.2 fun h => ?_⟩, rfl⟩
        · rw [← h, ψc.zero] at ht; exact lt_irrefl _ ht.1
        · rw [h, ψc.one] at ht; exact absurd (ht.2.trans_lt c1) (lt_irrefl _)
      obtain ⟨y1, y1I, e1y⟩ := clock _ u1
      obtain ⟨y2, y2I, e2y⟩ := clock _ u2
      have y12 : y1 ≠ y2 := fun h => ne12 (mul_left_cancel₀ c0.ne' (by rw [← e1y, ← e2y, h]))
      have val : ∀ y ∈ Ioo (0 : ℝ) 1, x.1.run (ψ y) = pt (Complex.exp (a.pos (IGBlueprint.Lib.N29_5.logit y))) :=
        fun y hy => by rw [ψr y (Ioo_subset_Icc_self hy), IGBlueprint.Lib.N77_4.proj_mem _ hy]
      set τ1 := IGBlueprint.Lib.N29_5.logit y1 with hτ1
      set τ2 := IGBlueprint.Lib.N29_5.logit y2 with hτ2
      have p1' : start = pt (Complex.exp (a.pos τ1)) := by rw [← val _ y1I, e1y, run1]
      have p2' : start = pt (Complex.exp (a.pos τ2)) := by rw [← val _ y2I, e2y, run2]
      have expq : Complex.exp (a.pos τ1) = Complex.exp (a.pos τ2) := OnePoint.coe_injective (p1'.symm.trans p2')
      have τne : τ1 ≠ τ2 := by
        intro h
        refine y12 (IGBlueprint.Lib.N29_5Fin.lt_strictMono.injOn y1I y2I ?_)
        exact h
      -- order them so that the first lift is the higher translate of the second
      have pick : ∃ σ τ : ℝ, ∃ k : ℕ, 1 ≤ k ∧ a.pos σ = deck k (a.pos τ) ∧ start = pt (Complex.exp (a.pos σ)) ∧
          (∀ z ≤ max σ τ, z ≤ max τ1 τ2) := by
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 expq
        have n0 : n ≠ 0 := by
          intro h
          rw [h, Int.cast_zero, zero_mul, add_zero] at hn
          exact τne (al.2.2.1 hn)
        have dk : ∀ (k : ℕ) (w : ℂ), deck k w = w + (k : ℂ) * (2 * Real.pi * Complex.I) := by
          intro k w
          unfold deck fullTurn; push_cast; ring
        rcases lt_or_gt_of_ne n0 with h | h
        · refine ⟨τ2, τ1, n.natAbs, by omega, ?_, p2', fun z hz => by rwa [max_comm] at hz⟩
          have : ((n.natAbs : ℕ) : ℂ) = -(n : ℂ) := by
            have : (n.natAbs : ℤ) = -n := by omega
            rw [← Int.cast_neg, ← this, Int.cast_natCast]
          rw [dk, this, hn]; ring
        · refine ⟨τ1, τ2, n.natAbs, by omega, ?_, p1', fun z hz => hz⟩
          have : ((n.natAbs : ℕ) : ℂ) = (n : ℂ) := by
            have : (n.natAbs : ℤ) = n := by omega
            conv_rhs => rw [← this]
            rw [Int.cast_natCast]
          rw [dk, this, hn]
      obtain ⟨σ, τ, k, k1, hqq, hstart', hmax⟩ := pick
      -- the lines and their order
      have line_of : ∀ i : ℤ, IGBlueprint.Lib.N29_1.ProperLine (deck i ∘ a.pos) := by
        intro i
        have re_ : ∀ w, (deck i w).re = w.re := fun w => by simp [deck, fullTurn]
        refine ⟨(show Continuous (deck i) by unfold deck; fun_prop).comp al.2.1,
          (show Function.Injective (deck i) from fun v w h => by unfold deck at h; exact add_right_cancel h).comp al.2.2.1,
          al.2.2.2.1.congr fun t => (re_ _).symm, al.2.2.2.2.congr fun t => (re_ _).symm⟩
      have pa : IGBlueprint.Lib.N29_1.ProperLine a.pos := ⟨al.2.1, al.2.2.1, al.2.2.2.1, al.2.2.2.2⟩
      have pb : IGBlueprint.Lib.N29_1.ProperLine b.pos := ⟨bl.2.1, bl.2.2.1, bl.2.2.2.1, bl.2.2.2.2⟩
      have d0' : deck 0 ∘ a.pos = a.pos := by funext t; simp [deck]
      have step : ∀ i : ℤ, IGBlueprint.Lib.N29_5Fin.Below (deck i ∘ a.pos) (deck (i + 1 : ℤ) ∘ a.pos) := by
        intro i
        obtain ⟨l1, l2, -⟩ := lifts.2.2 i
        exact ⟨l1.1.trans l2.1, l2.2.1.trans l1.2.1⟩
      have mono : ∀ n : ℕ, IGBlueprint.Lib.N29_5Fin.Below (deck (1 : ℤ) ∘ a.pos) (deck ((n + 1 : ℕ) : ℤ) ∘ a.pos) := by
        intro n
        induction n with
        | zero => exact IGBlueprint.Lib.N29_5Fin.Below.refl _
        | succ n ih =>
          refine ih.trans ?_
          have := step ((n + 1 : ℕ) : ℤ)
          push_cast at this ⊢
          exact this
      have mono' : IGBlueprint.Lib.N29_5Fin.Below (deck (1 : ℤ) ∘ a.pos) (deck (k : ℤ) ∘ a.pos) := by
        have := mono (k - 1)
        rwa [Nat.sub_add_cancel k1] at this
      set g : ℝ → ℂ := deck (k : ℤ) ∘ a.pos with hg
      have pg : IGBlueprint.Lib.N29_1.ProperLine g := line_of _
      have fg : IGBlueprint.Lib.N29_5Fin.Below a.pos g := by
        have h0 := step 0
        rw [d0', zero_add] at h0
        exact h0.trans mono'
      have hq : a.pos σ = g τ := by
        rw [hqq]; simp [hg]
      obtain ⟨l1', l2', -⟩ := lifts.2.2 0
      simp only [zero_add, d0] at l1' l2'
      have bf : ∀ r, b.pos r ∈ closure (IGBlueprint.Lib.N29_1.upSet a.pos) := fun r =>
        l1'.2.2.2 ⟨r, rfl⟩
      have bg : ∀ r, b.pos r ∈ closure (IGBlueprint.Lib.N29_1.downSet g) := fun r =>
        closure_mono mono'.1 (l2'.2.2.1 ⟨r, rfl⟩)
      obtain ⟨r₁, M, hr₁, near⟩ := IGBlueprint.Lib.N29_5Fin.po_passes pa pg fg hq pb bf bg
      obtain ⟨z₁, z₁I, ez⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt r₁
      have logit_lt : ∀ y, IGBlueprint.Lib.N29_5.logit y = IGBlueprint.Lib.N29_5Fin.lt y := fun _ => rfl
      have t₁I : χ z₁ ∈ unitInterval := χc.maps (Ioo_subset_Icc_self z₁I)
      have hit : x.2.run (χ z₁) = start := by
        rw [χr z₁ (Ioo_subset_Icc_self z₁I), IGBlueprint.Lib.N77_4.proj_mem _ z₁I, logit_lt, ez, hr₁, hstart']
      refine ⟨χ z₁, t₁I, hit, fun t ht => ?_⟩
      have tI : t ∈ unitInterval := ⟨ht.1, ht.2.trans t₁I.2⟩
      obtain ⟨z, zI, rfl⟩ := χc.surj tI
      have zle : z ≤ z₁ := by
        by_contra h
        have h' := not_le.1 h
        have := χc.mono (Ioo_subset_Icc_self z₁I) zI h'.le
        exact h'.ne' (χi zI (Ioo_subset_Icc_self z₁I) (le_antisymm ht.2 this))
      show x.2.run (χ z) ∈ I.fill
      rw [χr z zI]
      rcases eq_or_lt_of_le zI.1 with h0 | h0
      · rw [← h0, IGBlueprint.Lib.N77_4.proj_zero]
        exact Tfill zeroT
      have zo : z ∈ Ioo (0 : ℝ) 1 := ⟨h0, zle.trans_lt z₁I.2⟩
      rw [IGBlueprint.Lib.N77_4.proj_mem _ zo, logit_lt]
      have le_r : IGBlueprint.Lib.N29_5Fin.lt z ≤ r₁ := by
        rw [← ez]
        exact (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le zo z₁I).2 zle
      -- the images of the two half lines lie in the stub
      have inK : ∀ z' ≤ max τ1 τ2, (pt (Complex.exp (a.pos z')) : Sph) ∈ I.stub.trace := by
        intro z' hz'
        obtain ⟨y, yI, rfl⟩ := IGBlueprint.Lib.N29_5Fin.exists_lt z'
        rw [← logit_lt, ← val y yI]
        have big : ∃ y' ∈ Ioo (0 : ℝ) 1, y ≤ y' ∧ ψ y' ≤ c := by
          rcases le_max_iff.1 hz' with h | h
          · refine ⟨y1, y1I, (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le yI y1I).1 h, ?_⟩
            rw [e1y]; exact u1.2
          · refine ⟨y2, y2I, (IGBlueprint.Lib.N29_5Fin.lt_strictMono.le_iff_le yI y2I).1 h, ?_⟩
            rw [e2y]; exact u2.2
        obtain ⟨y', y'I, yy, le⟩ := big
        exact inT _ ⟨(ψc.maps (Ioo_subset_Icc_self yI)).1,
          (ψc.mono (Ioo_subset_Icc_self yI) (Ioo_subset_Icc_self y'I) yy).trans le⟩
      have expg : ∀ w, Complex.exp (g w) = Complex.exp (a.pos w) := by
        intro w
        have : g w = a.pos w + (k : ℤ) * (2 * Real.pi * Complex.I) := by
          simp only [hg, Function.comp, deck, fullTurn]; push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have KT : ∀ w ∈ a.pos '' Iic σ ∪ g '' Iic τ, (pt (Complex.exp w) : Sph) ∈ I.stub.trace := by
        rintro w (⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩)
        · exact inK z' (hmax z' (le_max_of_le_left hz'))
        · rw [expg]; exact inK z' (hmax z' (le_max_of_le_right hz'))
      have closedT : IsClosed I.stub.trace :=
        (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run I.stub)).isClosed
      exact IGBlueprint.Lib.N29_5Fin.po_mem_fill closedT zeroT KT (near _ le_r)
    obtain ⟨t₁, t₁I, hit, inF⟩ := key
    obtain ⟨at_start, sub⟩ := IGBlueprint.PathsOut.reach (pr x j) t₁I hit inF
    have : A.start = (pr x j).run ((pr x j).firstTime {start}) := Astart
    rw [show (S.trial δ u D ω).full = x from eX, this]
    refine Disjoint.mono_left sub ?_
    exact Set.disjoint_left.2 fun z hz hr => hr.2 hz

/-- Inside the annulus each full path is its crossing. -/
theorem paths_region (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ)
    (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair)
    (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ) :
    ∀ᵐ ω ∂S.μ, (S.trial δ u D ω).test = true → ∀ j : Bool,
      (S.trial δ u D ω).data.region ∩ (pr (S.trial δ u D ω).full j).trace =
        (S.trial δ u D ω).data.region ∩
          inRegion (S.trial δ u D ω).data (pr (S.trial δ u D ω).crossing j) := by
  filter_upwards [paths_outside p P hp hP u hu δ hm ht J hJ e S D] with ω hout htest j
  have c := cross_of_test δ u D (S.X ω) (S.Γ ω) (S.U ω) (e := e) htest
  change (S.trial δ u D ω).data.marked ∧
    crossProp (S.trial δ u D ω).data (S.trial δ u D ω).full (S.trial δ u D ω).crossing at c
  obtain ⟨hI, ⟨⟨hord, -, -⟩, p1, p2, -, -, c1, c2⟩⟩ := c
  obtain ⟨hinc, hfirst⟩ := hout htest j
  set T := S.trial δ u D ω
  have lines : Disjoint (pr T.data.outer.paths j).trace T.data.region := by
    have : T.data.region ⊆ (T.data.outer.paths.1.trace ∪ T.data.outer.paths.2.trace)ᶜ :=
      fun z hz => connectedComponentIn_subset _ _ hz.1
    refine disjoint_left.2 fun z hz hr => this hr ?_
    cases j
    · exact Or.inl hz
    · exact Or.inr hz
  have side := hord.1 j
  have side' : (pr T.crossing j).trace ⊆ closure T.data.strip := by
    cases j <;> exact side.2.2.2.1
  have nopole : pole ∉ (pr T.crossing j).trace := by
    cases j
    · exact p1
    · exact p2
  have after : ((pr T.crossing j).map (T.data.logPoint ∘ value)).join
        ((pr T.data.outer.paths j).between ((pr T.crossing j).map (T.data.logPoint ∘ value)).finish pole) =
      (pr T.full j).after ((pr T.full j).through {((pr T.crossing j).map (T.data.logPoint ∘ value)).start}) := by
    cases j
    · exact c1
    · exact c2
  rw [region_trace _ _ _ _ after hinc lines hfirst, trace_cross _ hI _ side' nopole]
  rfl

/-- F0, a fact about the source: the held cut is marked and separated, and the held path meets the region exactly in
its crossing. -/
theorem held_facts (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ)
    (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair)
    (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (ρ : Measure Seen) (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      z.1.marked ∧ z.1.separated ∧ z.1.region \ z.2.1.trace = z.1.region \ inRegion z.1 z.2.2 := by
  have := S.sb
  have := S.fin
  obtain ⟨-, -, hκ, hid, -⟩ := hML
  set T := S.trial δ u D with hT
  have obsT : Measurable fun x : OuterTrial =>
      (x.observation,x.data,x.auxiliary,x.crossing,x.full,x.field,x.test) := comap_measurable _
  have mtest : Measurable fun x : OuterTrial => x.test := obsT.snd.snd.snd.snd.snd.snd
  have mseen : Measurable (seenOf j) := by
    have mfull : Measurable fun x : OuterTrial => x.full := obsT.snd.snd.snd.snd.fst
    have mcross : Measurable fun x : OuterTrial => x.crossing := obsT.snd.snd.snd.fst
    have mdata : Measurable fun x : OuterTrial => x.data := obsT.snd.fst
    have mpr : Measurable fun y : DirectedPair => pr y j := by
      unfold pr
      cases j
      · exact measurable_fst
      · exact measurable_snd
    exact mdata.prodMk ((mpr.comp mfull).prodMk (mpr.comp mcross))
  have mtestset : MeasurableSet {x : OuterTrial | x.test = true} := mtest (measurableSet_singleton true)
  set E : Set S.Ω := {ω | (T ω).test = true} with hE
  have Em : NullMeasurableSet E S.μ := hae.nullMeasurableSet_preimage mtestset
  have fm : AEMeasurable (fun ω => seenOf j (T ω)) (S.μ.restrict E) :=
    mseen.comp_aemeasurable hae.restrict
  set d : Seen → ENNReal := fun z => κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) with hd
  have dm : AEMeasurable d ρ := by
    have h1 := (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hκ
    have h2 := h1.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
      Measurable fun z : Seen => (z.1, z.2.2))
    refine h2.congr (ae_of_all _ fun z => ?_)
    exact Measure.restrict_apply_univ _
  have law : (S.μ.restrict E).map (fun ω => seenOf j (T ω)) = ρ.withDensity d := by
    refine Measure.ext fun A hA => ?_
    have m1 : MeasurableSet {x : OuterTrial | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ (univ : Set Curve)) ∧
        x.test = true} := by
      have : {x : OuterTrial | (seenOf j x ∈ A ∧ pr x.crossing (!j) ∈ (univ : Set Curve)) ∧ x.test = true} =
          seenOf j ⁻¹' A ∩ {x | x.test = true} := by
        ext x; simp
      rw [this]
      exact (mseen hA).inter mtestset
    have q := hid A univ hA MeasurableSet.univ
    rw [show S.R δ u D = S.μ.map T from rfl, Measure.map_apply_of_aemeasurable hae m1] at q
    rw [Measure.map_apply_of_aemeasurable fm hA, Measure.restrict_apply₀' Em, withDensity_apply d hA]
    simp only [univ_inter] at q
    rw [show (∫⁻ a in A, d a ∂ρ) = ∫⁻ z in A, κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) ∂ρ from rfl, ← q]
    congr 1
    ext ω
    simp [hE]
  have : MeasurableSpace.CountablySeparated Seen := separated_seen
  have good : ∀ᵐ ω ∂(S.μ.restrict E), (seenOf j (T ω)).1.marked ∧ (seenOf j (T ω)).1.separated ∧
      (seenOf j (T ω)).1.region \ (seenOf j (T ω)).2.1.trace =
        (seenOf j (T ω)).1.region \ inRegion (seenOf j (T ω)).1 (seenOf j (T ω)).2.2 := by
    refine (ae_restrict_iff'₀ Em).2 ?_
    filter_upwards [paths_region p P hp hP u hu δ hm ht J hJ e S D] with ω hgeo hω
    have c := cut_of_test δ u D (S.X ω) (S.Γ ω) (S.U ω) (e := e) hω
    refine ⟨c.1, c.2, ?_⟩
    show (T ω).data.region \ (pr (T ω).full j).trace =
      (T ω).data.region \ inRegion (T ω).data (pr (T ω).crossing j)
    rw [← diff_self_inter, hgeo hω j, diff_self_inter]
  have := ae_map_of_ae_image (S.μ.restrict E) (fun ω => seenOf j (T ω)) fm
    (fun z : Seen => z.1.marked ∧ z.1.separated ∧ z.1.region \ z.2.1.trace = z.1.region \ inRegion z.1 z.2.2) good
  rw [law] at this
  filter_upwards [(ae_withDensity_iff' dm).1 this] with z hz hpos
  exact hz hpos.ne'

/-- F1, planar: the chambers of a held crossing `A`, carried to the plane. -/
structure ChamberGeometry (I : AnnularCut) (A : Curve) (s : Bool) : Prop where
  isOpen : ∀ D ∈ I.disks A s, IsOpen (cellDomain I D)
  disj : ∀ D ∈ I.disks A s, ∀ E ∈ I.disks A s, D.U ≠ E.U → Disjoint (cellDomain I D) (cellDomain I E)
  sub : ∀ D ∈ I.disks A s, cellDomain I D ⊆ pt ⁻¹' (I.region \ inRegion I A)
  rest : IsOpen (pt ⁻¹' (I.region \ inRegion I A) \ ⋃ D ∈ I.disks A s, cellDomain I D)
  chart : ∀ D ∈ I.disks A s, ∃ f : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto f QuantumZipper.H (cellDomain I D) ∧
    QuantumZipper.K3.IsConformalOnto (cellCoord I D) (cellDomain I D) QuantumZipper.H ∧
    (∀ z ∈ QuantumZipper.H, cellCoord I D (f z) = z) ∧ ∀ z ∈ cellDomain I D, f (cellCoord I D z) = z
  closed : ∀ D ∈ I.disks A s, IsClosed (cellStop I D)
  piece : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s,
    pt ⁻¹' inRegion I B ∩ cellDomain I D =
      cellDomain I D ∩ cellCoord I D ⁻¹' (pt ⁻¹' (cellPiece I D B).trace)
  cover : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
    pt ⁻¹' inRegion I B ∩ pt ⁻¹' (I.region \ inRegion I A) ⊆ ⋃ D ∈ I.disks A s, cellDomain I D
  countable : ((fun D : Chamber => D.U) '' I.disks A s).Countable
  nopole : ∀ D ∈ I.disks A s, pole ∉ closure D.U
  /-- One domain and one entrance reach the far edge (`last_chamber` of 78.2). -/
  last : ∀ D ∈ I.disks A s, ∀ D' ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty →
    (closure D'.U ∩ I.oneEdge).Nonempty → D.U = D'.U ∧ D.enter = D'.enter
  /-- The interior chambers are passed before the last entrance. -/
  before : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s,
    Disjoint (closure D.U) I.oneEdge → ∀ D0 ∈ I.disks A s, (closure D0.U ∩ I.oneEdge).Nonempty →
    D.piece (B.through {D0.enter}) = D.piece B ∧ (D.piece B).trace ⊆ closure D.U

attribute [-instance] IGBlueprint.curveTopology

theorem cum_adjacent (l r : ℝ) (s : IGBlueprint.Side) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Word.adjacent l r).cum s ρ = if s = .left then l else r := by
  rw [IGBlueprint.Lib.N61_1.cum_eq]
  cases s <;> simp [Word.adjacent, Word.atSide, Side.select, hρ]

theorem cum_start (a b l r : ℝ) (s : IGBlueprint.Side) (ρ : ℝ) :
    (⟨[(a, l)], [(b, r)]⟩ : Word).cum s ρ
      = if s = .left then (if |a| ≤ ρ then l else 0) else (if |b| ≤ ρ then r else 0) := by
  rw [IGBlueprint.Lib.N61_1.cum_eq]
  cases s <;> simp [Word.atSide, Side.select]

theorem word_gt (p : PairParameters) (hp : p.good) (second : Bool) (I : AnnularCut) (A : Curve)
    (D : Chamber) (s : IGBlueprint.Side) {r : ℝ} (hr : 0 ≤ r) : -2 < (I.word p second A D).cum s r := by
  have hl : 0 < lam p.q := IGBlueprint.Lib.N14_1.lam_pos' hp.1.1
  have h1 : 0 < p.d / lam p.q := div_pos hp.2.1 hl
  have h2 : 0 < (p.r - p.d) / lam p.q := div_pos (sub_pos.2 hp.2.2) hl
  have a : -2 < p.left := by unfold PairParameters.left; linarith
  have b : -2 < p.right := by unfold PairParameters.right; linarith
  have c : -2 < p.swap.left := by
    have e : p.swap.left = p.d / lam p.q - 2 := by
      show (p.r - (p.r - p.d)) / lam p.q - 2 = _
      rw [sub_sub_cancel]
    rw [e]; linarith
  have d : -2 < p.swap.right := by
    have e : p.swap.right = (p.r - p.d) / lam p.q - 2 := rfl
    rw [e]; linarith
  unfold AnnularCut.word
  dsimp only
  split_ifs
  · rw [PairParameters.word, cum_adjacent _ _ _ hr]; split_ifs <;> assumption
  · rw [cum_start]; split_ifs <;> first | assumption | norm_num
  · rw [PairParameters.word, cum_adjacent _ _ _ hr]; split_ifs <;> assumption

/-- The closed half plane goes onto the closure of the chamber. -/
theorem chart_image {D : Chamber} (hD : D.marked) : D.chart '' closure half = closure D.U := by
  have h : StripChart D.chart D.U D.enter D.leave := Classical.epsilon_spec hD
  have hb : BijOn D.chart half D.U := h.1.1.1.2.2.1
  have hc : ContinuousOn D.chart (closure half) := h.1.1.2
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  refine Subset.antisymm ?_ (closure_minimal ?_ (hK.image_of_continuousOn hc).isClosed)
  · rw [← hb.image_eq]; exact hc.image_closure
  · rw [← hb.image_eq]; exact image_mono subset_closure

/-! ### The logarithmic chart of the cut -/

section LogChart

variable (I : AnnularCut)

noncomputable def Lc (w : ℂ) : ℂ := value (I.logPoint w)

theorem pole_not_region (hI : I.marked) : pole ∉ I.region := by
  intro h
  have h1 : pole ∈ connectedComponentIn ((I.outer.paths.1.trace ∪ I.outer.paths.2.trace)ᶜ) (pt 0) := h.1
  apply connectedComponentIn_subset _ _ h1
  left
  have hf : I.outer.paths.1.finish = pole := hI.1.1
  have h2 : I.outer.paths.1.finish ∈ I.outer.paths.1.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact hf ▸ h2

theorem exp_mem_ring {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
  have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
    rw [Complex.norm_exp]; simp
  have hw' : w.re ∈ Ioo 0 I.modulus := hw
  refine ⟨?_, ?_⟩
  · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
  · rw [e, Real.exp_lt_one_iff]; linarith [hw'.2]

theorem log_region (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : I.logPoint w ∈ I.region :=
  (hI.2.2.2.2.1.1.2.2.1).mapsTo ⟨_, exp_mem_ring I hw, rfl⟩

theorem pt_Lc (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : pt (Lc I w) = I.logPoint w := by
  have h : I.logPoint w ≠ pole := fun e => pole_not_region I hI (e ▸ log_region I hI hw)
  unfold Lc
  induction hx : I.logPoint w using OnePoint.rec with
  | infty => exact absurd hx h
  | coe z => rfl

theorem openStrip_open : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

theorem ring_open (s : ℝ) : IsOpen (AnnularCut.ring s) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem coord_diff (hI : I.marked) : DifferentiableOn ℂ (localCoord I.map) (AnnularCut.ring I.modulus) := by
  intro u hu
  have hm : pt u ∈ pt '' AnnularCut.ring I.modulus := ⟨u, hu, rfl⟩
  refine (hI.2.2.2.2.1.1.2.2.2.2 u hm ?_).differentiableWithinAt
  exact fun e => pole_not_region I hI (e ▸ (hI.2.2.2.2.1.1.2.2.1).mapsTo hm)

theorem coord_inj (hI : I.marked) : InjOn (localCoord I.map) (AnnularCut.ring I.modulus) := by
  intro u hu v hv e
  have hb := hI.2.2.2.2.1.1.2.2.1
  have key : ∀ x ∈ AnnularCut.ring I.modulus, I.map (pt x) = pt (localCoord I.map x) := by
    intro x hx
    have h : I.map (pt x) ≠ pole := fun e => pole_not_region I hI (e ▸ hb.mapsTo ⟨x, hx, rfl⟩)
    unfold localCoord
    induction hy : I.map (pt x) using OnePoint.rec with
    | infty => exact absurd hy h
    | coe z => simp [Function.comp, hy]; rfl
  have : I.map (pt u) = I.map (pt v) := by rw [key u hu, key v hv, e]
  exact OnePoint.coe_injective (hb.injOn ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ this)

theorem Lc_diff (hI : I.marked) : DifferentiableOn ℂ (Lc I) I.openStrip := by
  have h : Differentiable ℂ fun w : ℂ => Complex.exp (w - (I.modulus : ℂ)) :=
    Complex.differentiable_exp.comp (differentiable_id.sub_const _)
  exact (coord_diff I hI).comp h.differentiableOn fun w hw => exp_mem_ring I hw

theorem Lc_eq (hI : I.marked) {w v : ℂ} (hw : w ∈ I.openStrip) (hv : v ∈ I.openStrip)
    (e : Lc I w = Lc I v) : ∃ k : ℤ, w = v + (k : ℂ) * (2 * Real.pi * Complex.I) := by
  have h := coord_inj I hI (exp_mem_ring I hw) (exp_mem_ring I hv) e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by linear_combination hn⟩

theorem log_periodic (w : ℂ) (k : ℤ) :
    I.logPoint (w + (k : ℂ) * (2 * Real.pi * Complex.I)) = I.logPoint w := by
  unfold AnnularCut.logPoint
  have : w + (k : ℂ) * (2 * Real.pi * Complex.I) - (I.modulus : ℂ)
      = w - I.modulus + (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem log_surj (hI : I.marked) {z : Sph} (hz : z ∈ I.region) :
    ∃ w ∈ I.openStrip, I.logPoint w = z := by
  obtain ⟨x, ⟨u, hu, rfl⟩, e⟩ := (hI.2.2.2.2.1.1.2.2.1).surjOn hz
  have u0 : 0 < ‖u‖ := (Real.exp_pos _).trans hu.1
  have un : u ≠ 0 := norm_pos_iff.1 u0
  refine ⟨Complex.log u + I.modulus, ?_, ?_⟩
  · show (Complex.log u + (I.modulus : ℂ)).re ∈ Ioo 0 I.modulus
    rw [Complex.add_re, Complex.log_re, Complex.ofReal_re]
    have a : -I.modulus < Real.log ‖u‖ := (Real.lt_log_iff_exp_lt u0).2 hu.1
    have b : Real.log ‖u‖ < 0 := Real.log_neg u0 hu.2
    exact ⟨by linarith, by linarith⟩
  · unfold AnnularCut.logPoint
    rw [add_sub_cancel_right, Complex.exp_log un, e]

theorem log_boundary (hI : I.marked) {w : ℂ} (hw : w.re ∈ Icc 0 I.modulus) (hn : w ∉ I.openStrip) :
    I.logPoint w ∉ I.region := by
  intro h
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨v, hv, ev⟩ := log_surj I hI h
  set e : ℂ → ℂ := fun w => Complex.exp (w - (I.modulus : ℂ)) with he
  have ec : Continuous e := by fun_prop
  have cl : w ∈ closure I.openStrip := by
    have : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hm.ne]; exact hw
  haveI : (𝓝[I.openStrip] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 cl
  have into : Tendsto (fun x => pt (e x)) (𝓝[I.openStrip] w) (𝓝[closure (pt '' AnnularCut.ring I.modulus)] (pt (e w))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_coe.comp ec).tendsto w).mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_of_forall fun x hx => subset_closure ⟨_, exp_mem_ring I hx, rfl⟩
  have mem : pt (e w) ∈ closure (pt '' AnnularCut.ring I.modulus) :=
    isClosed_closure.mem_of_tendsto (into.mono_right nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun x hx => subset_closure ⟨_, exp_mem_ring I hx, rfl⟩)
  have lim : Tendsto I.logPoint (𝓝[I.openStrip] w) (𝓝 (I.logPoint w)) :=
    (hI.2.2.2.2.1.2 (pt (e w)) mem).tendsto.comp into
  have ne : e w ≠ e v := by
    intro q
    have n1 : ‖e w‖ = Real.exp (w.re - I.modulus) := by rw [he]; simp [Complex.norm_exp]
    have n2 : ‖e v‖ = Real.exp (v.re - I.modulus) := by rw [he]; simp [Complex.norm_exp]
    rw [q, n2] at n1
    have : v.re = w.re := by linarith [Real.exp_injective n1]
    exact hn (show w.re ∈ Ioo 0 I.modulus from this ▸ hv)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, Metric.ball (e v) δ ⊆ AnnularCut.ring I.modulus ∧ e w ∉ Metric.closedBall (e v) δ := by
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (ring_open I.modulus) _ (exp_mem_ring I hv)
    have d : 0 < dist (e w) (e v) := dist_pos.2 ne
    refine ⟨min r (dist (e w) (e v) / 2), lt_min r0 (by linarith), ?_, ?_⟩
    · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr
    · rw [Metric.mem_closedBall, not_le]
      exact (min_le_right _ _).trans_lt (by linarith)
  have op : IsOpen (localCoord I.map '' Metric.ball (e v) δ) :=
    (QuantumZipper.CA.univalentOPH Metric.isOpen_ball ((coord_diff I hI).mono hδ.1)
      ((coord_inj I hI).mono hδ.1)).open_target
  have Op : IsOpen (pt '' (localCoord I.map '' Metric.ball (e v) δ)) := OnePoint.isOpen_image_coe.2 op
  have inO : I.logPoint w ∈ pt '' (localCoord I.map '' Metric.ball (e v) δ) := by
    refine ⟨Lc I v, ⟨e v, Metric.mem_ball_self δ0, rfl⟩, ?_⟩
    rw [pt_Lc I hI hv, ev]
  have near : ∀ᶠ x in 𝓝[I.openStrip] w, e x ∈ Metric.closedBall (e v) δ := by
    filter_upwards [lim (Op.mem_nhds inO), self_mem_nhdsWithin] with x hx xs
    obtain ⟨_, ⟨u, hu, rfl⟩, q⟩ := hx
    have q' : Lc I x = localCoord I.map u := by
      apply OnePoint.coe_injective
      exact (pt_Lc I hI xs).trans q.symm
    have : e x = u := coord_inj I hI (exp_mem_ring I xs) (hδ.1 hu) q'
    exact this ▸ Metric.ball_subset_closedBall hu
  exact hδ.2 (Metric.isClosed_closedBall.mem_of_tendsto
    ((ec.tendsto w).mono_left nhdsWithin_le_nhds) near)

end LogChart

/-! ### What is left of the planar picture -/

/-- The strip between the two lifts of the held path. -/
structure GapFacts (I : AnnularCut) (A : Curve) (s : Bool) : Prop where
  isOpen : IsOpen (I.gap A s)
  fund : ∀ z ∈ I.gap A s, ∀ k : ℤ, z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s → k = 0
  inside : ∀ a ∈ A.trace, ∃ v : ℂ, a = pt v ∧ v.re ∈ Icc 0 I.modulus
  other : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
    ∀ b ∈ B.trace, ∃ v : ℂ, b = pt v ∧ v.re ∈ Icc 0 I.modulus
  off : ∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus → ∀ a ∈ A.trace, ∀ k : ℤ,
    z ≠ value a + (k : ℂ) * (2 * Real.pi * Complex.I)
  cover : ∀ z : ℂ, z.re ∈ Ioo 0 I.modulus →
    (∀ a ∈ A.trace, ∀ k : ℤ, z ≠ value a + (k : ℂ) * (2 * Real.pi * Complex.I)) →
    ∃ k : ℤ, z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s
  bounded : Bornology.IsBounded (I.gap A s ∩ {z | z.re ∈ Ioo 0 I.modulus})
  path : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → B.Simple ∧ pole ∉ B.trace ∧
    B.firstTime (pt '' {z : ℂ | z.re = I.modulus}) = 1 ∧
    ∃ τ : ℝ, IGBlueprint.Lib.N77_4.Cross I.modulus τ (IGBlueprint.Lib.N77_4.uc B)
  lines : ∃ β γ : ℝ → ℂ, IGBlueprint.Lib.N29_1.ProperLine β ∧ IGBlueprint.Lib.N29_1.ProperLine γ ∧
    I.gap A s = IGBlueprint.Lib.N29_1.upSet β ∩ IGBlueprint.Lib.N29_1.downSet γ ∧
    (∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ t ∈ Icc (0 : ℝ) 1,
      IGBlueprint.Lib.N77_4.uc B t ∈ closure (IGBlueprint.Lib.N29_1.upSet β) ∧
      IGBlueprint.Lib.N77_4.uc B t ∈ closure (IGBlueprint.Lib.N29_1.downSet γ)) ∧
    ∃ p q : ℝ, ∀ y : ℂ, y.re = I.modulus →
      (y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) ↔ p ≤ y.im) ∧
      (y ∈ closure (IGBlueprint.Lib.N29_1.downSet γ) ↔ y.im ≤ q)
  apart : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ,
    IGBlueprint.Lib.N77_4.uc B t + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ I.gap A s → k = 0

open Classical in
/-- The part of the moving path which belongs to a chamber. -/
noncomputable def chamberPiece (I : AnnularCut) (D : Chamber) (B : Curve) : Curve :=
  if Disjoint (closure D.U) I.oneEdge then D.piece B else B.after (B.through {D.enter})

/-- The pockets of the strip between the two lifts are the chambers, and the moving path goes through them. -/
structure PocketFacts (I : AnnularCut) (A : Curve) (s : Bool) : Prop where
  reach : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus →
    (∃ b ∈ B.trace, ∃ k : ℤ, z = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) → ∃ D ∈ I.disks A s, pt z ∈ D.U
  stays : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s,
    (chamberPiece I D B).trace ⊆ closure D.U
  meets : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s, ∀ w : ℂ, pt w ∈ D.U →
    ((∃ b ∈ B.trace, ∃ k : ℤ, w = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) ↔
      pt w ∈ (chamberPiece I D B).trace)
  last : ∀ D ∈ I.disks A s, ∀ D' ∈ I.disks A s, (closure D.U ∩ I.oneEdge).Nonempty →
    (closure D'.U ∩ I.oneEdge).Nonempty → D.U = D'.U ∧ D.enter = D'.enter
  before : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ D ∈ I.disks A s,
    Disjoint (closure D.U) I.oneEdge → ∀ D0 ∈ I.disks A s, (closure D0.U ∩ I.oneEdge).Nonempty →
    D.piece (B.through {D0.enter}) = D.piece B ∧ (D.piece B).trace ⊆ closure D.U

theorem chamber_geometry_of (I : AnnularCut) (hI : I.marked) (A : Curve) (s : Bool)
    (G : GapFacts I A s) (P : PocketFacts I A s)
    (off : ∀ w ∈ I.gap A s, w.re ∈ Ioo 0 I.modulus →
      pt w ∉ (I.pieces A s).1.trace ∧ pt w ∉ (I.pieces A s).2.trace) : ChamberGeometry I A s := by
  -- a chamber lies in the open strip and in the gap
  have mem : ∀ D ∈ I.disks A s, ∀ w : ℂ, pt w ∈ D.U → w ∈ I.openStrip ∧ w ∈ I.gap A s := by
    intro D hD w hw
    refine ⟨?_, ?_⟩
    · obtain ⟨z, -, e⟩ := hD.1
      have := connectedComponentIn_subset _ _ (e ▸ hw)
      obtain ⟨v, hv, q⟩ := this.1
      exact OnePoint.coe_injective q ▸ hv
    · obtain ⟨v, hv, q⟩ := hD.2.2.1 hw
      exact OnePoint.coe_injective q ▸ hv
  have inj : ∀ w v : ℂ, w ∈ I.openStrip → w ∈ I.gap A s → v ∈ I.openStrip → v ∈ I.gap A s →
      Lc I w = Lc I v → w = v := by
    intro w v ws wg vs vg e
    obtain ⟨k, hk⟩ := Lc_eq I hI ws vs e
    have := G.fund v vg k (hk ▸ wg)
    rw [hk, this]; simp
  have dom : ∀ D ∈ I.disks A s, cellDomain I D = Lc I '' (pt ⁻¹' D.U) := by
    intro D hD
    ext z
    constructor
    · rintro ⟨w, hw, e⟩
      refine ⟨w, hw, ?_⟩
      apply OnePoint.coe_injective
      exact (pt_Lc I hI (mem D hD w hw).1).trans e
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, (pt_Lc I hI (mem D hD w hw).1).symm⟩
  have chartS : ∀ D ∈ I.disks A s, StripChart D.chart D.U D.enter D.leave :=
    fun D hD => Classical.epsilon_spec hD.2.1
  have Uopen : ∀ D ∈ I.disks A s, IsOpen D.U := fun D hD => (chartS D hD).1.1.1.2.1.1
  have U'open : ∀ D ∈ I.disks A s, IsOpen (pt ⁻¹' D.U) :=
    fun D hD => (Uopen D hD).preimage OnePoint.continuous_coe
  have U'sub : ∀ D ∈ I.disks A s, pt ⁻¹' D.U ⊆ I.openStrip := fun D hD w hw => (mem D hD w hw).1
  have Linj : ∀ D ∈ I.disks A s, InjOn (Lc I) (pt ⁻¹' D.U) := fun D hD w hw v hv e =>
    inj w v (mem D hD w hw).1 (mem D hD w hw).2 (mem D hD v hv).1 (mem D hD v hv).2 e
  have dopen : ∀ D ∈ I.disks A s, IsOpen (cellDomain I D) := by
    intro D hD
    rw [dom D hD]
    exact (QuantumZipper.CA.univalentOPH (U'open D hD) ((Lc_diff I hI).mono (U'sub D hD)) (Linj D hD)).open_target
  -- the uniformization of a chamber in the plane
  have phi : ∀ D ∈ I.disks A s, ∀ ζ ∈ QuantumZipper.H,
      D.chart (pt ζ) = pt (value (D.chart (pt ζ))) ∧ pt (value (D.chart (pt ζ))) ∈ D.U := by
    intro D hD ζ hζ
    have hu : D.chart (pt ζ) ∈ D.U := (chartS D hD).1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
    have : ∃ v, pt v = D.chart (pt ζ) := by
      obtain ⟨z, -, e⟩ := hD.1
      have h := connectedComponentIn_subset _ _ (e ▸ hu)
      obtain ⟨v, -, q⟩ := h.1
      exact ⟨v, q⟩
    obtain ⟨v, hv⟩ := this
    have : value (D.chart (pt ζ)) = v := by rw [← hv]; rfl
    rw [this]
    exact ⟨hv.symm, hv ▸ hu⟩
  have coord : ∀ D ∈ I.disks A s, ∀ w : ℂ, pt w ∈ D.U → ∃ ζ ∈ QuantumZipper.H,
      D.chart (pt ζ) = pt w ∧ InverseOn D.chart (closure half) (pt w) = pt ζ ∧ cellCoord I D (Lc I w) = ζ := by
    intro D hD w hw
    obtain ⟨x, ⟨ζ, hζ, rfl⟩, e⟩ := (chartS D hD).1.1.1.2.2.1.surjOn hw
    have h1 : pt ζ ∈ closure half := subset_closure ⟨ζ, hζ, rfl⟩
    have inv : InverseOn D.chart (closure half) (pt w) = pt ζ := by
      have sp := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ D.chart x = pt w) ⟨_, h1, e⟩
      exact (chartS D hD).2 sp.1 h1 (sp.2.trans e.symm)
    refine ⟨ζ, hζ, e, inv, ?_⟩
    have ex : ∃ v, pt v ∈ D.U ∧ I.logPoint v = pt (Lc I w) := ⟨w, hw, (pt_Lc I hI (mem D hD w hw).1).symm⟩
    have sp := Classical.epsilon_spec ex
    have : Classical.epsilon (fun v => pt v ∈ D.U ∧ I.logPoint v = pt (Lc I w)) = w := by
      refine Linj D hD sp.1 hw ?_
      apply OnePoint.coe_injective
      exact (pt_Lc I hI (mem D hD _ sp.1).1).trans sp.2
    unfold cellCoord
    rw [this, inv]; rfl
  have chart : ∀ D ∈ I.disks A s, ∃ f : ℂ → ℂ,
      QuantumZipper.K3.IsConformalOnto f QuantumZipper.H (cellDomain I D) ∧
      QuantumZipper.K3.IsConformalOnto (cellCoord I D) (cellDomain I D) QuantumZipper.H ∧
      (∀ z ∈ QuantumZipper.H, cellCoord I D (f z) = z) ∧ ∀ z ∈ cellDomain I D, f (cellCoord I D z) = z := by
    intro D hD
    set φ : ℂ → ℂ := fun ζ => value (D.chart (pt ζ)) with hφ
    have oH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have φU : MapsTo φ QuantumZipper.H (pt ⁻¹' D.U) := fun ζ hζ => (phi D hD ζ hζ).2
    have φd : DifferentiableOn ℂ φ QuantumZipper.H := by
      intro ζ hζ
      have hh : pt ζ ∈ half := ⟨ζ, hζ, rfl⟩
      refine ((chartS D hD).1.1.1.2.2.2.2 ζ hh ?_).differentiableWithinAt
      rw [(phi D hD ζ hζ).1]
      exact OnePoint.coe_ne_infty _
    have φi : InjOn φ QuantumZipper.H := by
      intro a ha b hb e
      have e' : D.chart (pt a) = D.chart (pt b) := by
        rw [(phi D hD a ha).1, (phi D hD b hb).1]
        exact congrArg pt e
      exact OnePoint.coe_injective ((chartS D hD).1.1.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ e')
    have fd : DifferentiableOn ℂ (Lc I ∘ φ) QuantumZipper.H :=
      (Lc_diff I hI).comp φd fun ζ hζ => U'sub D hD (φU hζ)
    have fi : InjOn (Lc I ∘ φ) QuantumZipper.H := fun a ha b hb e =>
      φi ha hb (Linj D hD (φU ha) (φU hb) e)
    have key : ∀ ζ ∈ QuantumZipper.H, cellCoord I D (Lc I (φ ζ)) = ζ := by
      intro ζ hζ
      obtain ⟨ζ', hζ', e, -, c⟩ := coord D hD (φ ζ) (φU hζ)
      rw [c]
      exact OnePoint.coe_injective ((chartS D hD).1.1.1.2.2.1.injOn ⟨ζ', hζ', rfl⟩ ⟨ζ, hζ, rfl⟩
        (e.trans (phi D hD ζ hζ).1.symm))
    have im : (Lc I ∘ φ) '' QuantumZipper.H = cellDomain I D := by
      rw [dom D hD, image_comp]
      congr 1
      refine Subset.antisymm (image_subset_iff.2 φU) fun w hw => ?_
      obtain ⟨ζ, hζ, e, -, -⟩ := coord D hD w hw
      exact ⟨ζ, hζ, by simp only [hφ, e]; rfl⟩
    have hf : QuantumZipper.K3.IsConformalOnto (Lc I ∘ φ) QuantumZipper.H (cellDomain I D) :=
      ⟨oH, fd, fi, im, fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn oH fd fi hz⟩
    have fg : ∀ z ∈ cellDomain I D, (Lc I ∘ φ) (cellCoord I D z) = z := by
      intro z hz
      rw [← im] at hz
      obtain ⟨ζ, hζ, rfl⟩ := hz
      rw [show cellCoord I D ((Lc I ∘ φ) ζ) = ζ from key ζ hζ]
    have hs := QuantumZipper.K3.isConformalOnto_symm hf
    set g := (QuantumZipper.CA.univalentOPH hf.isOpen hf.diffOn hf.injOn).symm with hg
    have eq : EqOn (cellCoord I D) g (cellDomain I D) := by
      intro z hz
      have a : g z ∈ QuantumZipper.H := hs.image_eq ▸ mem_image_of_mem _ hz
      have b : (Lc I ∘ φ) (g z) = z :=
        QuantumZipper.CA.univalentOPH_apply_symm_apply hf.isOpen hf.diffOn hf.injOn (hf.image_eq.symm ▸ hz)
      conv_lhs => rw [← b]
      exact key _ a
    have oD := dopen D hD
    refine ⟨_, hf, ⟨oD, hs.diffOn.congr eq, ?_, ?_, ?_⟩, key, fg⟩
    · intro a ha b hb e
      exact hs.injOn ha hb (by rw [← eq ha, ← eq hb, e])
    · rw [eq.image_eq]; exact hs.image_eq
    · intro z hz
      rw [(Filter.eventuallyEq_of_mem (oD.mem_nhds hz) eq).deriv_eq]
      exact hs.deriv_ne z hz
  have nopole : ∀ D ∈ I.disks A s, pole ∉ closure D.U := by
    intro D hD h
    have K : IsCompact (closure (I.gap A s ∩ {z | z.re ∈ Ioo 0 I.modulus})) := G.bounded.isCompact_closure
    have sub : D.U ⊆ pt '' closure (I.gap A s ∩ {z | z.re ∈ Ioo 0 I.modulus}) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := hD.2.2.1 hx
      exact ⟨v, subset_closure ⟨hv, (mem D hD v hx).1⟩, rfl⟩
    obtain ⟨v, -, q⟩ := closure_minimal sub (K.image OnePoint.continuous_coe).isClosed h
    exact OnePoint.coe_ne_infty _ q
  have Kc : ∀ D ∈ I.disks A s, D.chart '' closure half = closure D.U := fun D hD => chart_image hD.2.1
  have closedStop : ∀ D ∈ I.disks A s, IsClosed (cellStop I D) := by
    intro D hD
    have E : IsClosed (I.oneEdge ∪ {pole}) := by
      rw [OnePoint.isClosed_iff_of_mem (Or.inr rfl)]
      have : ((↑) : ℂ → Sph) ⁻¹' (I.oneEdge ∪ {pole}) = {z | z.re = I.modulus} := by
        ext z
        constructor
        · rintro (⟨v, hv, q⟩ | q)
          · exact OnePoint.coe_injective q ▸ hv
          · exact absurd q (OnePoint.coe_ne_infty _)
        · exact fun hz => Or.inl ⟨z, hz, rfl⟩
      rw [this]
      exact isClosed_eq Complex.continuous_re continuous_const
    have eq : cellStop I D = closure half ∩ D.chart ⁻¹' (closure D.U ∩ (I.oneEdge ∪ {pole})) := by
      ext y
      constructor
      · rintro ⟨t, ⟨tU, te⟩, rfl⟩
        have ex : ∃ x, x ∈ closure half ∧ D.chart x = t := by
          rw [← Kc D hD] at tU; exact tU
        have sp := Classical.epsilon_spec ex
        refine ⟨sp.1, ?_⟩
        have : D.chart (InverseOn D.chart (closure half) t) = t := sp.2
        rw [mem_preimage, this]
        exact ⟨tU, Or.inl te⟩
      · rintro ⟨hy, hU, hE⟩
        refine ⟨D.chart y, ⟨hU, hE.resolve_right fun q => ?_⟩, ?_⟩
        · exact nopole D hD (mem_singleton_iff.1 q ▸ hU)
        · have sp := Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ D.chart x = D.chart y) ⟨y, hy, rfl⟩
          exact (chartS D hD).2 sp.1 hy sp.2
    rw [eq]
    exact (chartS D hD).1.1.2.preimage_isClosed_of_isClosed isClosed_closure (isClosed_closure.inter E)
  -- a point of a chamber is on the image of a path iff a lift of it is on the path
  have onPath : ∀ (B : Curve), (∀ b ∈ B.trace, ∃ v : ℂ, b = pt v ∧ v.re ∈ Icc 0 I.modulus) →
      ∀ w ∈ I.openStrip, (I.logPoint w ∈ inRegion I B ↔
        ∃ b ∈ B.trace, ∃ k : ℤ, w = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
    intro B hB w hw
    constructor
    · rintro ⟨b, hb, e⟩
      obtain ⟨v, rfl, hv⟩ := hB b hb
      have e' : I.logPoint v = I.logPoint w := e
      have vs : v ∈ I.openStrip := by
        by_contra n
        exact log_boundary I hI hv n (e' ▸ log_region I hI hw)
      obtain ⟨k, hk⟩ := Lc_eq I hI hw vs (congrArg value e'.symm)
      exact ⟨_, hb, k, hk⟩
    · rintro ⟨b, hb, k, hk⟩
      refine ⟨b, hb, ?_⟩
      show I.logPoint (value b) = I.logPoint w
      rw [hk, log_periodic]
  have shift : ∀ z : ℂ, pt z ∈ I.region → pt z ∉ inRegion I A → ∃ w : ℂ, w ∈ I.gap A s ∧ w.re ∈ Ioo 0 I.modulus ∧
      pt (Lc I w) = pt z := by
    intro z hz hA
    obtain ⟨w, hw, e⟩ := log_surj I hI hz
    have off' : ∀ a ∈ A.trace, ∀ k : ℤ, w ≠ value a + (k : ℂ) * (2 * Real.pi * Complex.I) :=
      fun a ha k q => hA (e ▸ (onPath A G.inside w hw).2 ⟨a, ha, k, q⟩)
    obtain ⟨k, hk⟩ := G.cover w hw off'
    have hw' : (w + (k : ℂ) * (2 * Real.pi * Complex.I)).re ∈ Ioo 0 I.modulus := by
      have : (w + (k : ℂ) * (2 * Real.pi * Complex.I)).re = w.re := by simp
      rw [this]; exact hw
    refine ⟨_, hk, hw', ?_⟩
    rw [pt_Lc I hI hw', log_periodic, ← pt_Lc I hI hw]
    rw [pt_Lc I hI hw, e]
  have sub : ∀ D ∈ I.disks A s, cellDomain I D ⊆ pt ⁻¹' (I.region \ inRegion I A) := by
    intro D hD z hz
    obtain ⟨w, hw, e⟩ := hz
    have ws := (mem D hD w hw).1
    refine ⟨e ▸ log_region I hI ws, fun h => ?_⟩
    obtain ⟨a, ha, k, q⟩ := (onPath A G.inside w ws).1 (e ▸ h)
    exact G.off w (mem D hD w hw).2 ws a ha k q
  refine
    { isOpen := dopen
      disj := ?_
      sub := sub
      rest := ?_
      chart := chart
      closed := closedStop
      piece := ?_
      cover := ?_
      countable := ?_
      nopole := nopole
      last := P.last
      before := P.before }
  · intro D hD E hE ne
    rw [Set.disjoint_left]
    intro z hD' hE'
    rw [dom D hD] at hD'
    rw [dom E hE] at hE'
    obtain ⟨w, hw, e⟩ := hD'
    obtain ⟨v, hv, e'⟩ := hE'
    have q : w = v := inj w v (mem D hD w hw).1 (mem D hD w hw).2 (mem E hE v hv).1 (mem E hE v hv).2 (e.trans e'.symm)
    subst q
    obtain ⟨x, -, a⟩ := hD.1
    obtain ⟨y, -, b⟩ := hE.1
    apply ne
    have a' : pt w ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) x := a ▸ hw
    have b' : pt w ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) y := b ▸ hv
    rw [a, b]
    exact (connectedComponentIn_eq a').trans (connectedComponentIn_eq b').symm
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hnot⟩
    obtain ⟨w, wg, ws, e⟩ := shift z hz.1 hz.2
    have op : IsOpen (I.gap A s ∩ {v | v.re ∈ Ioo 0 I.modulus}) :=
      G.isOpen.inter (isOpen_Ioo.preimage Complex.continuous_re)
    obtain ⟨r, r0, rb⟩ := Metric.isOpen_iff.1 op w ⟨wg, ws⟩
    set V := pt '' Metric.ball w r
    have Vsub : V ⊆ I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) := by
      rintro - ⟨v, hv, rfl⟩
      refine ⟨⟨v, (rb hv).2, rfl⟩, fun h => ?_⟩
      exact h.elim (off v (rb hv).1 (rb hv).2).1 (off v (rb hv).1 (rb hv).2).2
    have Vcon : IsPreconnected V :=
      (convex_ball w r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have none : ∀ D ∈ I.disks A s, ∀ v ∈ Metric.ball w r, pt v ∉ D.U := by
      intro D hD v hv h
      obtain ⟨x, -, q⟩ := hD.1
      have h' : pt v ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) x := q ▸ h
      have : V ⊆ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) x := by
        rw [connectedComponentIn_eq h']
        exact Vcon.subset_connectedComponentIn (mem_image_of_mem _ hv) Vsub
      have wU : pt w ∈ D.U := q ▸ this (mem_image_of_mem _ (Metric.mem_ball_self r0))
      exact hnot (mem_iUnion₂.2 ⟨D, hD, w, wU, (pt_Lc I hI ws).symm.trans e⟩)
    have img : IsOpen (Lc I '' Metric.ball w r) :=
      (QuantumZipper.CA.univalentOPH Metric.isOpen_ball
        ((Lc_diff I hI).mono fun v hv => (rb hv).2)
        fun a ha b hb q => inj a b (rb ha).2 (rb ha).1 (rb hb).2 (rb hb).1 q).open_target
    have zmem : z ∈ Lc I '' Metric.ball w r := ⟨w, Metric.mem_ball_self r0, OnePoint.coe_injective e⟩
    refine Filter.mem_of_superset (img.mem_nhds zmem) ?_
    rintro - ⟨v, hv, rfl⟩
    have vs := (rb hv).2
    refine ⟨⟨by rw [pt_Lc I hI vs]; exact log_region I hI vs, fun h => ?_⟩, fun h => ?_⟩
    · rw [pt_Lc I hI vs] at h
      obtain ⟨a, ha, k, q⟩ := (onPath A G.inside v vs).1 h
      exact G.off v (rb hv).1 vs a ha k q
    · obtain ⟨D, hD, h⟩ := mem_iUnion₂.1 h
      rw [dom D hD] at h
      obtain ⟨u, hu, q⟩ := h
      have us := (mem D hD u hu).1
      have : u = v := inj u v us (mem D hD u hu).2 vs (rb hv).1 q
      exact none D hD v hv (this ▸ hu)
  · intro B hB D hD
    have stays := P.stays B hB D hD
    have Kh : IsCompact (closure half) := isClosed_closure.isCompact
    have cont : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) :=
      Kc D hD ▸ IGBlueprint.Lib.N14_1.continuousOn_inverseOn Kh (chartS D hD).1.1.2 (chartS D hD).2
    have trace : (cellPiece I D B).trace = InverseOn D.chart (closure half) '' (chamberPiece I D B).trace :=
      IGBlueprint.Lib.N4_1.trace_map_compact isClosed_closure.isCompact stays cont
    have step : ∀ w : ℂ, pt w ∈ D.U → (pt (Lc I w) ∈ inRegion I B ↔
        pt (cellCoord I D (Lc I w)) ∈ (cellPiece I D B).trace) := by
      intro w hw
      have ws := (mem D hD w hw).1
      obtain ⟨ζ, -, ec, inv, c⟩ := coord D hD w hw
      rw [pt_Lc I hI ws, onPath B (G.other B hB) w ws, P.meets B hB D hD w hw, c, trace]
      constructor
      · exact fun h => ⟨_, h, inv⟩
      · rintro ⟨t, ht, q⟩
        have ex : ∃ x, x ∈ closure half ∧ D.chart x = t := by
          have := stays ht
          rw [← Kc D hD] at this; exact this
        have sp := Classical.epsilon_spec ex
        have h2 : D.chart (InverseOn D.chart (closure half) t) = t := sp.2
        rw [q, ec] at h2
        exact h2 ▸ ht
    rw [dom D hD]
    ext z
    constructor
    · rintro ⟨h, w, hw, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (step w hw).1 h⟩
    · rintro ⟨⟨w, hw, rfl⟩, h⟩
      exact ⟨(step w hw).2 h, w, hw, rfl⟩
  · intro B hB z hz
    obtain ⟨w, wg, ws, e⟩ := shift z hz.2.1 hz.2.2
    have hb : pt (Lc I w) ∈ inRegion I B := e.symm ▸ hz.1
    rw [pt_Lc I hI ws] at hb
    obtain ⟨D, hD, h⟩ := P.reach B hB w wg ws ((onPath B (G.other B hB) w ws).1 hb)
    exact mem_iUnion₂.2 ⟨D, hD, w, h, (pt_Lc I hI ws).symm.trans e⟩
  · refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun U : Set Sph => pt ⁻¹' U)
      (a := (fun D : Chamber => D.U) '' I.disks A s) ?_ ?_ ?_
    · rintro U ⟨D, hD, rfl⟩ V ⟨E, hE, rfl⟩ ne
      obtain ⟨x, -, a⟩ := hD.1
      obtain ⟨y, -, b⟩ := hE.1
      refine Set.disjoint_left.2 fun p hp hq => ne ?_
      have hp' : pt p ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) x := a ▸ hp
      have hq' : pt p ∈ connectedComponentIn (I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace)) y := b ▸ hq
      show D.U = E.U
      rw [a, b]
      exact (connectedComponentIn_eq hp').trans (connectedComponentIn_eq hq').symm
    · rintro U ⟨D, hD, rfl⟩; exact U'open D hD
    · rintro U ⟨D, hD, rfl⟩
      obtain ⟨x, hx⟩ := ((chartS D hD).1.1.1.2.1.2).nonempty
      obtain ⟨v, -, rfl⟩ := hD.2.2.1 hx
      exact ⟨v, hx⟩

/-! The held paths of the strip (copied from `N78_LastCore`, whose imports bring the old records). -/

/-- A held path of the strip which starts at the point of height `σ` of the left edge. -/
structure CrossPath (m σ : ℝ) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt ((σ : ℂ) * Complex.I)
  finish : c.finish ∈ pt '' {z : ℂ | z.re = m}
  cl : c.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})
  first : c.firstTime (pt '' {z : ℂ | z.re = m}) = 1
  finite : pole ∉ c.trace

theorem CrossPath.cross {m σ : ℝ} {c : Curve} (hm : 0 < m) (h : CrossPath m σ c) :
    IGBlueprint.Lib.N77_4.Cross m σ (IGBlueprint.Lib.N77_4.uc c) :=
  IGBlueprint.Lib.N77_4.cross_uc hm h.simple h.finite h.start h.finish h.cl

/-- The lift of a held path by `k` turns. -/
noncomputable def lifted (c : Curve) (k : ℤ) (t : ℝ) : ℂ :=
  IGBlueprint.Lib.N77_4.uc c t + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I

theorem lifted_re (c : Curve) (k : ℤ) (t : ℝ) :
    (lifted c k t).re = (IGBlueprint.Lib.N77_4.uc c t).re := by
  simp [lifted]

theorem CrossPath.liftedCross {m σ : ℝ} {c : Curve} (hm : 0 < m) (h : CrossPath m σ c) (k : ℤ) :
    IGBlueprint.Lib.N77_4.Cross m (σ + 2 * Real.pi * k) (lifted c k) := by
  have P := h.cross hm
  refine
    { cont := P.cont.add continuousOn_const
      inj := fun s hs t ht e => P.inj hs ht (add_right_cancel e)
      zero := ?_
      re := fun t ht => by rw [lifted_re]; exact P.re t ht
      one := by rw [lifted_re]; exact P.one }
  show IGBlueprint.Lib.N77_4.uc c 0 + _ = _
  rw [P.zero]
  push_cast
  ring

/-- The closures of the two sides of a line which leaves the strip once, on the far edge. -/
theorem edge_sides {β : ℝ → ℂ} (L : IGBlueprint.Lib.N29_1.ProperLine β) {m c M : ℝ} (one : (β 1).re = m)
    (only : ∀ t, (β t).re = m → t = 1) (high : ∀ z : ℂ, c + M < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet β)
    (low : ∀ z : ℂ, z.im < c - M → z ∈ IGBlueprint.Lib.N29_1.downSet β) (y : ℂ) (hy : y.re = m) :
    (y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) ↔ (β 1).im ≤ y.im) ∧
      (y ∈ closure (IGBlueprint.Lib.N29_1.downSet β) ↔ y.im ≤ (β 1).im) := by
  have S := L.sides
  have cov := S.2.2.2.1
  have up : ∀ z : ℂ, z.re = m → (β 1).im < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet β := by
    intro z hz h
    set R : Set ℂ := {w | w.re = m} ∩ {w | z.im ≤ w.im} with hR
    have pc : IsPreconnected R :=
      ((convex_hyperplane (𝕜 := ℝ) Complex.reLm.isLinear m).inter (convex_halfSpace_im_ge z.im)).isPreconnected
    have sub : R ⊆ IGBlueprint.Lib.N29_1.upSet β ∪ IGBlueprint.Lib.N29_1.downSet β := by
      rw [cov]
      rintro w ⟨w1, w2⟩ ⟨t, rfl⟩
      have := only t w1
      have w2' : z.im ≤ (β t).im := w2
      rw [this] at w2'
      linarith
    refine pc.subset_left_of_subset_union S.1 S.2.1 S.2.2.1 sub ?_ ⟨hz, le_refl z.im⟩
    set h0 : ℝ := max z.im (c + M + 1) with e
    refine ⟨⟨m, h0⟩, ⟨rfl, show z.im ≤ h0 from le_max_left _ _⟩, high _ ?_⟩
    have : c + M + 1 ≤ h0 := le_max_right _ _
    show c + M < h0
    linarith
  have dn : ∀ z : ℂ, z.re = m → z.im < (β 1).im → z ∈ IGBlueprint.Lib.N29_1.downSet β := by
    intro z hz h
    set R : Set ℂ := {w | w.re = m} ∩ {w | w.im ≤ z.im} with hR
    have pc : IsPreconnected R :=
      ((convex_hyperplane (𝕜 := ℝ) Complex.reLm.isLinear m).inter (convex_halfSpace_im_le z.im)).isPreconnected
    have sub : R ⊆ IGBlueprint.Lib.N29_1.downSet β ∪ IGBlueprint.Lib.N29_1.upSet β := by
      rw [union_comm, cov]
      rintro w ⟨w1, w2⟩ ⟨t, rfl⟩
      have := only t w1
      have w2' : (β t).im ≤ z.im := w2
      rw [this] at w2'
      linarith
    refine pc.subset_left_of_subset_union S.2.1 S.1 S.2.2.1.symm sub ?_ ⟨hz, le_refl z.im⟩
    set h0 : ℝ := min z.im (c - M - 1) with e
    refine ⟨⟨m, h0⟩, ⟨rfl, show h0 ≤ z.im from min_le_left _ _⟩, low _ ?_⟩
    have : h0 ≤ c - M - 1 := min_le_right _ _
    show h0 < c - M
    linarith
  have on : y.im = (β 1).im → y ∈ range β := fun h => ⟨1, Complex.ext (one.trans hy.symm) h.symm⟩
  constructor
  · constructor
    · intro h
      by_contra hn
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h _ S.2.1 (dn y hy (not_le.1 hn))
      exact Set.disjoint_left.1 S.2.2.1 w2 w1
    · intro h
      rcases h.lt_or_eq with h | h
      · exact subset_closure (up y hy h)
      · exact (L.subset_closure_sides (on h.symm)).1
  · constructor
    · intro h
      by_contra hn
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 h _ S.1 (up y hy (not_le.1 hn))
      exact Set.disjoint_left.1 S.2.2.1 w1 w2
    · intro h
      rcases h.lt_or_eq with h | h
      · exact subset_closure (dn y hy h)
      · exact (L.subset_closure_sides (on h)).2

theorem gap_facts (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.ordered (if s then (A, B) else (B, A))) : GapFacts I A s := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have pos : ∀ (Y : Curve) (k : ℤ),
      ((I.extendedLine Y).translate k).pos = IGBlueprint.Lib.N77_4.extPath (lifted Y k) := by
    intro Y k
    have e : (I.extendedLine Y).pos = IGBlueprint.Lib.N77_4.extPath (IGBlueprint.Lib.N77_4.uc Y) :=
      IGBlueprint.Lib.N77_4.pos_eq ⟨I.modulus, I.driver, I.force⟩ Y
    funext t
    show deck k ((I.extendedLine Y).pos t) = _
    rw [e]
    simp only [deck, IGBlueprint.Lib.N77_4.extPath, lifted, fullTurn]
    push_cast
    ring
  -- both members of an ordered pair are held paths
  have held : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) →
      (∃ σ, CrossPath I.modulus σ A) ∧ (∃ σ, CrossPath I.modulus σ B) := by
    intro B hB
    have poles : pole ∉ (if s then (A, B) else (B, A)).1.trace ∧
        pole ∉ (if s then (A, B) else (B, A)).2.trace :=
      IGBlueprint.Lib.N77_4.no_pole ⟨I.modulus, I.driver, I.force⟩ _ _
        ⟨(hB.1 false).1, (hB.1 false).2.1, (hB.1 false).2.2.1, (hB.1 false).2.2.2.1⟩
        ⟨(hB.1 true).1, (hB.1 true).2.1, (hB.1 true).2.2.1, (hB.1 true).2.2.2.1⟩
        (fun j => ⟨(hB.2.2 j).1, (hB.2.2 j).2.1⟩)
    have mk : ∀ (Y : Curve) (e : Bool),
        (Y = if e then (if s then (A, B) else (B, A)).2 else (if s then (A, B) else (B, A)).1) →
        pole ∉ Y.trace → CrossPath I.modulus (if e then I.force else I.driver) Y := by
      intro Y e hY hp
      have q := hB.1 e
      rw [← hY] at q
      obtain ⟨q1, q2, q3, q4, q5, -⟩ := q
      exact ⟨q1, q2, q3, q4, q5, hp⟩
    cases s
    · exact ⟨⟨_, mk A true rfl poles.2⟩, ⟨_, mk B false rfl poles.1⟩⟩
    · exact ⟨⟨_, mk A false rfl poles.1⟩, ⟨_, mk B true rfl poles.2⟩⟩
  obtain ⟨B₀, hB₀⟩ := hA
  obtain ⟨⟨σ, HA⟩, ⟨τ, HB⟩⟩ := held B₀ hB₀
  set P : ℤ → ℝ → ℂ := fun k => IGBlueprint.Lib.N77_4.extPath (lifted A k) with hP
  have PL : ∀ (Y : Curve) (ρ : ℝ), CrossPath I.modulus ρ Y → ∀ k,
      IGBlueprint.Lib.N29_1.ProperLine (IGBlueprint.Lib.N77_4.extPath (lifted Y k)) :=
    fun Y ρ h k => (h.liftedCross hm k).properLine hm
  have L : ∀ k, IGBlueprint.Lib.N29_1.ProperLine (P k) := PL A σ HA
  have step : ∀ k : ℤ, IGBlueprint.Lib.N29_5Fin.Below (P k) (P (k + 1)) := by
    intro k
    have low : ∀ (Y Z : Curve) (ρ ρ' : ℝ), CrossPath I.modulus ρ Y → CrossPath I.modulus ρ' Z → ∀ i j : ℤ,
        ((I.extendedLine Y).translate i).lower ((I.extendedLine Z).translate j) →
        IGBlueprint.Lib.N29_5Fin.Below (IGBlueprint.Lib.N77_4.extPath (lifted Y i))
          (IGBlueprint.Lib.N77_4.extPath (lifted Z j)) := by
      intro Y Z ρ ρ' hY hZ i j h
      have q := h.2.2.1
      change range ((I.extendedLine Y).translate i).pos ⊆
        closure (IGBlueprint.Lib.N29_1.downSet ((I.extendedLine Z).translate j).pos) at q
      rw [pos, pos] at q
      exact IGBlueprint.Lib.N29_5Fin.below_of_down (PL Y ρ hY i) (PL Z ρ' hZ j) q
    cases s
    · have o : I.ordered (B₀, A) := hB₀
      exact (low A B₀ σ τ HA HB k (k + 1) (o.2.2 k).2.1).trans
        (low B₀ A τ σ HB HA (k + 1) (k + 1) (o.2.2 (k + 1)).1)
    · have o : I.ordered (A, B₀) := hB₀
      exact (low A B₀ σ τ HA HB k k (o.2.2 k).1).trans (low B₀ A τ σ HB HA k (k + 1) (o.2.2 k).2.1)
  have mono : ∀ j k : ℤ, j ≤ k → IGBlueprint.Lib.N29_5Fin.Below (P j) (P k) := by
    intro j k h
    induction k, h using Int.le_induction with
    | base => exact ⟨Subset.rfl, Subset.rfl⟩
    | succ k _ ih => exact ih.trans (step k)
  have sd := fun k => (L k).sides
  have noBoth : ∀ k z, z ∈ IGBlueprint.Lib.N29_1.upSet (P k) → z ∈ IGBlueprint.Lib.N29_1.downSet (P k) → False :=
    fun k z a b => Set.disjoint_left.1 (sd k).2.2.1 a b
  have shift : ∀ (j k : ℤ) (z : ℂ),
      (z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.upSet (P (j + k)) ↔
          z ∈ IGBlueprint.Lib.N29_1.upSet (P j)) ∧
        (z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.downSet (P (j + k)) ↔
          z ∈ IGBlueprint.Lib.N29_1.downSet (P j)) := by
    intro j k z
    refine IGBlueprint.Lib.N29_1.sides_translate (L j) (L (j + k)) ?_ z
    have e : P (j + k) = (fun z => z + (k : ℂ) * (2 * Real.pi * Complex.I)) ∘ P j := by
      funext t
      simp only [hP, Function.comp, IGBlueprint.Lib.N77_4.extPath, lifted]
      push_cast
      ring
    rw [e, range_comp]
  -- a bound on the heights of the held path
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ k t, |(P k t).im - 2 * Real.pi * k| ≤ M := by
    have c : ContinuousOn (IGBlueprint.Lib.N77_4.uc A) (Icc 0 1) := (HA.cross hm).cont
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c
    have b : ∀ u ∈ Icc (0 : ℝ) 1, |(IGBlueprint.Lib.N77_4.uc A u).im| ≤ M :=
      fun u hu => (Complex.abs_im_le_norm _).trans (hM u hu)
    refine ⟨M, fun k t => ?_⟩
    have key : ∃ u ∈ Icc (0 : ℝ) 1, (P k t).im = (IGBlueprint.Lib.N77_4.uc A u).im + 2 * Real.pi * k := by
      simp only [hP]
      rcases le_total t 0 with h0 | h0
      · exact ⟨0, left_mem_Icc.2 zero_le_one, by
          rw [IGBlueprint.Lib.N77_4.extPath_left _ h0]; simp [lifted]⟩
      rcases le_total 1 t with h1 | h1
      · exact ⟨1, right_mem_Icc.2 zero_le_one, by
          rw [IGBlueprint.Lib.N77_4.extPath_right _ h1]; simp [lifted]⟩
      exact ⟨t, ⟨h0, h1⟩, by
        rw [IGBlueprint.Lib.N77_4.extPath_mid _ ⟨h0, h1⟩]; simp [lifted]⟩
    obtain ⟨u, hu, e⟩ := key
    rw [e, add_sub_cancel_right]
    exact b u hu
  have high : ∀ (k : ℤ) (z : ℂ), 2 * Real.pi * k + M < z.im → z ∈ IGBlueprint.Lib.N29_1.upSet (P k) := by
    intro k z hz
    have sub : {w : ℂ | z.im ≤ w.im} ⊆ (range (P k))ᶜ := by
      rintro w hw ⟨t, rfl⟩
      have := (abs_le.1 (hM k t)).2
      have hw' : z.im ≤ (P k t).im := hw
      linarith
    have pc : IsPreconnected {w : ℂ | z.im ≤ w.im} := (convex_halfSpace_im_ge z.im).isPreconnected
    refine eventually_atTop.2 ⟨z.im, fun y hy => ?_⟩
    exact pc.subset_connectedComponentIn (show (y : ℂ) * Complex.I ∈ {w : ℂ | z.im ≤ w.im} by simpa using hy)
      sub (show z ∈ {w : ℂ | z.im ≤ w.im} from le_refl z.im)
  have low : ∀ (k : ℤ) (z : ℂ), z.im < 2 * Real.pi * k - M → z ∈ IGBlueprint.Lib.N29_1.downSet (P k) := by
    intro k z hz
    have sub : {w : ℂ | w.im ≤ z.im} ⊆ (range (P k))ᶜ := by
      rintro w hw ⟨t, rfl⟩
      have := (abs_le.1 (hM k t)).1
      have hw' : (P k t).im ≤ z.im := hw
      linarith
    have pc : IsPreconnected {w : ℂ | w.im ≤ z.im} := (convex_halfSpace_im_le z.im).isPreconnected
    refine eventually_atBot.2 ⟨z.im, fun y hy => ?_⟩
    exact pc.subset_connectedComponentIn (show (y : ℂ) * Complex.I ∈ {w : ℂ | w.im ≤ z.im} by simpa using hy)
      sub (show z ∈ {w : ℂ | w.im ≤ z.im} from le_refl z.im)
  set k0 : ℤ := if s then 0 else -1 with hk0
  have gapeq : I.gap A s = IGBlueprint.Lib.N29_1.upSet (P k0) ∩ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1)) := by
    have t0 : I.extendedLine A = (I.extendedLine A).translate 0 := by
      have : deck 0 = id := by funext w; simp [deck]
      show _ = ({I.extendedLine A with pos := deck 0 ∘ (I.extendedLine A).pos} : Passage)
      rw [this]; rfl
    have up : ∀ k : ℤ, ((I.extendedLine A).translate k).above = IGBlueprint.Lib.N29_1.upSet (P k) := by
      intro k
      show IGBlueprint.Lib.N29_1.upSet ((I.extendedLine A).translate k).pos = _
      rw [pos]
    have dn : ∀ k : ℤ, ((I.extendedLine A).translate k).below = IGBlueprint.Lib.N29_1.downSet (P k) := by
      intro k
      show IGBlueprint.Lib.N29_1.downSet ((I.extendedLine A).translate k).pos = _
      rw [pos]
    have up0 : (I.extendedLine A).above = IGBlueprint.Lib.N29_1.upSet (P 0) := by rw [t0]; exact up 0
    have dn0 : (I.extendedLine A).below = IGBlueprint.Lib.N29_1.downSet (P 0) := by rw [t0]; exact dn 0
    unfold AnnularCut.gap
    cases s
    · simp only [hk0, Bool.false_eq_true, if_false]
      rw [up (-1), dn0]; rfl
    · simp only [hk0, if_true]
      rw [up0, dn 1]; rfl
  have inStrip : ∀ (Y : Curve) (ρ : ℝ), CrossPath I.modulus ρ Y →
      ∀ a ∈ Y.trace, ∃ v : ℂ, a = pt v ∧ v.re ∈ Icc 0 I.modulus := by
    intro Y ρ h a ha
    have c := h.cl ha
    induction a using OnePoint.rec with
    | infty => exact absurd ha h.finite
    | coe v =>
      refine ⟨v, rfl, ?_⟩
      have : v ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact c
      have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
      rwa [e, Complex.closure_preimage_re, closure_Ioo hm.ne] at this
  -- a point of the open strip which is on a lifted line is a point of the path, moved
  have onLine : ∀ (k : ℤ) (z : ℂ), z.re ∈ Ioo 0 I.modulus → z ∈ range (P k) →
      ∃ a ∈ A.trace, z = value a + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rintro k z hz ⟨t, rfl⟩
    have C := HA.cross hm
    have t01 : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨not_lt.1 fun h0 => ?_, not_lt.1 fun h1 => ?_⟩
      · rw [show P k t = lifted A k 0 + (t : ℂ) from
          IGBlueprint.Lib.N77_4.extPath_left _ h0.le] at hz
        have : (lifted A k 0).re = 0 := by
          rw [lifted_re, C.zero]; simp
        rw [Complex.add_re, this, Complex.ofReal_re] at hz
        exact absurd hz.1 (by linarith)
      · rw [show P k t = lifted A k 1 + ((t - 1 : ℝ) : ℂ) from
          IGBlueprint.Lib.N77_4.extPath_right _ h1.le] at hz
        have : (lifted A k 1).re = I.modulus := by
          rw [lifted_re]; exact C.one
        rw [Complex.add_re, this, Complex.ofReal_re] at hz
        exact absurd hz.2 (by linarith)
    refine ⟨A.run t, ⟨t, t01, rfl⟩, ?_⟩
    rw [show P k t = lifted A k t from IGBlueprint.Lib.N77_4.extPath_mid _ t01]
    simp only [lifted, IGBlueprint.Lib.N77_4.uc]
    push_cast
    ring
  have inn : ∀ B : Curve, I.ordered (if s then (A, B) else (B, A)) → ∀ t ∈ Icc (0 : ℝ) 1,
      IGBlueprint.Lib.N77_4.uc B t ∈ closure (IGBlueprint.Lib.N29_1.upSet (P k0)) ∧
      IGBlueprint.Lib.N77_4.uc B t ∈ closure (IGBlueprint.Lib.N29_1.downSet (P (k0 + 1))) := by
    intro B hB t ht
    obtain ⟨τ', HB'⟩ := (held B hB).2
    set Q : ℝ → ℂ := IGBlueprint.Lib.N77_4.extPath (lifted B 0) with hQ
    have QL := PL B τ' HB' 0
    have zr : IGBlueprint.Lib.N77_4.uc B t ∈ range Q := by
      refine ⟨t, ?_⟩
      rw [hQ, IGBlueprint.Lib.N77_4.extPath_mid _ ht]
      simp [lifted]
    have low' : ∀ (Y Z : Curve) (ρ ρ' : ℝ), CrossPath I.modulus ρ Y → CrossPath I.modulus ρ' Z → ∀ i j : ℤ,
        ((I.extendedLine Y).translate i).lower ((I.extendedLine Z).translate j) →
        IGBlueprint.Lib.N29_5Fin.Below (IGBlueprint.Lib.N77_4.extPath (lifted Y i))
          (IGBlueprint.Lib.N77_4.extPath (lifted Z j)) := by
      intro Y Z ρ ρ' hY hZ i j h
      have q := h.2.2.1
      change range ((I.extendedLine Y).translate i).pos ⊆
        closure (IGBlueprint.Lib.N29_1.downSet ((I.extendedLine Z).translate j).pos) at q
      rw [pos, pos] at q
      exact IGBlueprint.Lib.N29_5Fin.below_of_down (PL Y ρ hY i) (PL Z ρ' hZ j) q
    have between : IGBlueprint.Lib.N29_5Fin.Below (P k0) Q ∧
        IGBlueprint.Lib.N29_5Fin.Below Q (P (k0 + 1)) := by
      rw [hk0]
      cases s
      · have o : I.ordered (B, A) := hB
        exact ⟨low' A B σ τ' HA HB' (-1) 0 (o.2.2 (-1)).2.1, low' B A τ' σ HB' HA 0 0 (o.2.2 0).1⟩
      · have o : I.ordered (A, B) := hB
        exact ⟨low' A B σ τ' HA HB' 0 0 (o.2.2 0).1, low' B A τ' σ HB' HA 0 1 (o.2.2 0).2.1⟩
    have cl := QL.subset_closure_sides zr
    exact ⟨closure_mono between.1.2 cl.1, closure_mono between.2.1 cl.2⟩
  refine
    { isOpen := ?_
      fund := ?_
      inside := inStrip A σ HA
      other := fun B hB b hb => ?_
      off := ?_
      cover := ?_
      bounded := ?_
      path := fun B hB => ?_
      lines := ?_
      apart := ?_ }
  · rw [gapeq]; exact (sd k0).1.inter (sd (k0 + 1)).2.1
  · intro z hz k hk
    rw [gapeq] at hz hk
    have no : ∀ (z : ℂ) (k : ℤ), 1 ≤ k → z ∈ IGBlueprint.Lib.N29_1.upSet (P k0) →
        z + (k : ℂ) * (2 * Real.pi * Complex.I) ∈ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1)) → False := by
      intro z k k1 u d
      have e : k0 + 1 = (k0 + 1 - k) + k := by ring
      rw [e] at d
      have d' := (shift (k0 + 1 - k) k z).2.1 d
      exact noBoth k0 z u ((mono (k0 + 1 - k) k0 (by omega)).1 d')
    rcases lt_trichotomy k 0 with h | h | h
    · refine (no (z + (k : ℂ) * (2 * Real.pi * Complex.I)) (-k) (by omega) hk.1 ?_).elim
      have : z + (k : ℂ) * (2 * Real.pi * Complex.I) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = z := by
        push_cast; ring
      rw [this]; exact hz.2
    · exact h
    · exact (no z k (by omega) hz.1 hk.2).elim
  · obtain ⟨ρ, h⟩ := (held B hB).2
    exact inStrip B ρ h b hb
  · intro z hz hzr a ha k e
    rw [gapeq] at hz
    obtain ⟨t, ht, ea⟩ := ha
    have zr : z ∈ range (P k) := by
      refine ⟨t, ?_⟩
      rw [show P k t = lifted A k t from IGBlueprint.Lib.N77_4.extPath_mid _ ht, e, ← ea]
      simp only [lifted, IGBlueprint.Lib.N77_4.uc]
      push_cast
      ring
    rcases le_or_gt k k0 with h | h
    · have c : z ∈ closure (IGBlueprint.Lib.N29_1.downSet (P k0)) :=
        closure_mono (mono k k0 h).1 ((L k).subset_closure_sides zr).2
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c _ (sd k0).1 hz.1
      exact noBoth k0 w w1 w2
    · have c : z ∈ closure (IGBlueprint.Lib.N29_1.upSet (P (k0 + 1))) :=
        closure_mono (mono (k0 + 1) k (by omega)).2 ((L k).subset_closure_sides zr).1
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c _ (sd (k0 + 1)).2.1 hz.2
      exact noBoth (k0 + 1) w w2 w1
  · intro z hz off
    have notOn : ∀ k, z ∉ range (P k) := by
      intro k h
      obtain ⟨a, ha, e⟩ := onLine k z hz h
      exact off a ha k e
    have pi0 : 0 < 2 * Real.pi := Real.two_pi_pos
    have ex : ∃ k : ℤ, z ∈ IGBlueprint.Lib.N29_1.upSet (P k) := by
      obtain ⟨n, hn⟩ := exists_int_lt ((z.im - M) / (2 * Real.pi))
      refine ⟨n, high n z ?_⟩
      have := (lt_div_iff₀ pi0).1 hn
      linarith
    have bd : ∃ b : ℤ, ∀ k, z ∈ IGBlueprint.Lib.N29_1.upSet (P k) → k ≤ b := by
      obtain ⟨n, hn⟩ := exists_int_gt ((z.im + M) / (2 * Real.pi))
      refine ⟨n, fun k hk => ?_⟩
      by_contra h
      have d : z ∈ IGBlueprint.Lib.N29_1.downSet (P n) := by
        refine low n z ?_
        have := (div_lt_iff₀ pi0).1 hn
        linarith
      exact noBoth k z hk ((mono n k (by omega)).1 d)
    obtain ⟨k, hk, top⟩ := Int.exists_greatest_of_bdd bd ex
    have d : z ∈ IGBlueprint.Lib.N29_1.downSet (P (k + 1)) := by
      have c : z ∈ IGBlueprint.Lib.N29_1.upSet (P (k + 1)) ∪ IGBlueprint.Lib.N29_1.downSet (P (k + 1)) := by
        rw [(sd (k + 1)).2.2.2.1]; exact notOn (k + 1)
      exact c.resolve_left fun u => by have := top _ u; omega
    refine ⟨k0 - k, ?_⟩
    rw [gapeq]
    have e1 : k0 = k + (k0 - k) := by ring
    have e2 : k0 + 1 = (k + 1) + (k0 - k) := by ring
    constructor
    · have := (shift k (k0 - k) z).1.2 hk
      rwa [← e1] at this
    · have := (shift (k + 1) (k0 - k) z).2.2 d
      rwa [← e2] at this
  · rw [gapeq]
    have box : IsCompact (Icc (0 : ℝ) I.modulus ×ℂ
        Icc (2 * Real.pi * k0 - M) (2 * Real.pi * (k0 + 1 : ℤ) + M)) := isCompact_Icc.reProdIm isCompact_Icc
    refine box.isBounded.subset ?_
    rintro z ⟨⟨u, d⟩, hz⟩
    have hz' : z.re ∈ Ioo 0 I.modulus := hz
    refine ⟨Ioo_subset_Icc_self hz', ?_, ?_⟩
    · refine not_lt.1 fun h => noBoth k0 z u (low k0 z h)
    · refine not_lt.1 fun h => noBoth (k0 + 1) z (high (k0 + 1) z h) d
  · obtain ⟨ρ, h⟩ := (held B hB).2
    exact ⟨h.simple, h.finite, h.first, ρ, h.cross hm⟩
  · have one : ∀ k, (P k 1).re = I.modulus := by
      intro k
      rw [show P k 1 = lifted A k 1 from
        IGBlueprint.Lib.N77_4.extPath_mid _ (right_mem_Icc.2 zero_le_one), lifted_re]
      exact (HA.cross hm).one
    have only : ∀ k t, (P k t).re = I.modulus → t = 1 := by
      intro k t h
      have C := HA.cross hm
      rcases lt_trichotomy t 1 with t1 | t1 | t1
      · exfalso
        rcases le_total t 0 with h0 | h0
        · rw [show P k t = lifted A k 0 + (t : ℂ) from
            IGBlueprint.Lib.N77_4.extPath_left _ h0] at h
          have : (lifted A k 0).re = 0 := by
            rw [lifted_re, C.zero]; simp
          rw [Complex.add_re, this, Complex.ofReal_re] at h
          linarith
        have t01 : t ∈ Icc (0 : ℝ) 1 := ⟨h0, t1.le⟩
        rw [show P k t = lifted A k t from IGBlueprint.Lib.N77_4.extPath_mid _ t01, lifted_re] at h
        have mem : A.run t ∈ pt '' {z : ℂ | z.re = I.modulus} := by
          rw [IGBlueprint.Lib.N77_4.run_eq_pt HA.finite t01]
          exact ⟨_, h, rfl⟩
        have : A.firstTime (pt '' {z : ℂ | z.re = I.modulus}) ≤ t :=
          csInf_le ⟨0, by
            rintro x (rfl | hx)
            · exact zero_le_one
            · exact hx.1.1⟩ (Or.inr ⟨t01, mem⟩)
        rw [HA.first] at this
        linarith
      · exact t1
      · exfalso
        rw [show P k t = lifted A k 1 + ((t - 1 : ℝ) : ℂ) from
          IGBlueprint.Lib.N77_4.extPath_right _ t1.le] at h
        have : (lifted A k 1).re = I.modulus := by rw [lifted_re]; exact C.one
        rw [Complex.add_re, this, Complex.ofReal_re] at h
        linarith
    have es := fun k => edge_sides (L k) (one k) (only k) (c := 2 * Real.pi * k) (M := M) (high k) (low k)
    refine ⟨P k0, P (k0 + 1), L k0, L (k0 + 1), gapeq, ?_, (P k0 1).im, (P (k0 + 1) 1).im,
      fun y hy => ⟨(es k0 y hy).1, (es (k0 + 1) y hy).2⟩⟩
    exact inn
  · intro B hB t ht k hk
    rw [gapeq] at hk
    have c := inn B hB t ht
    set z := IGBlueprint.Lib.N77_4.uc B t
    rcases lt_trichotomy k 0 with h | h | h
    · have u : z ∈ IGBlueprint.Lib.N29_1.upSet (P (k0 - k)) :=
        (shift (k0 - k) k z).1.1 (by rw [show k0 - k + k = k0 by ring]; exact hk.1)
      have u' := (mono (k0 + 1) (k0 - k) (by omega)).2 u
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c.2 _ (sd (k0 + 1)).1 u'
      exact (noBoth (k0 + 1) w w1 w2).elim
    · exact h
    · have d : z ∈ IGBlueprint.Lib.N29_1.downSet (P (k0 + 1 - k)) :=
        (shift (k0 + 1 - k) k z).2.1 (by rw [show k0 + 1 - k + k = k0 + 1 by ring]; exact hk.2)
      have d' := (mono (k0 + 1 - k) k0 (by omega)).1 d
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 c.1 _ (sd k0).2.1 d'
      exact (noBoth k0 w w2 w1).elim

/-- The inner arcs of the pieces lie on the left edge and the other parts on lifts of the held path, so neither piece
meets the open strip inside the gap. -/
theorem pieces_off (I : AnnularCut) (hs : I.separated) (A : Curve) (s : Bool) (G : GapFacts I A s)
    (hA : ∃ B, I.ordered (if s then (A, B) else (B, A))) :
    ∀ w ∈ I.gap A s, w.re ∈ Ioo 0 I.modulus →
      pt w ∉ (I.pieces A s).1.trace ∧ pt w ∉ (I.pieces A s).2.trace := by
  intro w wg ws
  have cont : ∀ (f : ℂ → ℂ) (hf : Continuous (OnePoint.map f)) (c : Curve),
      ContinuousOn (atInfinity f ∘ c.run) unitInterval := fun f hf c =>
    (hf.comp (IGBlueprint.Lib.N17_2Window.continuous_run c)).continuousOn
  have mul : Continuous (OnePoint.map fun z : ℂ => z * Complex.I) :=
    (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous
  have dk : ∀ k : ℤ, Continuous (OnePoint.map (deck k)) := fun k =>
    (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).onePointCongr.continuous
  have arc : ∀ a b : ℝ, ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).finish = pt (b * Complex.I) ∧
      pt w ∉ ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace := by
    intro a b
    have lc : Continuous fun t : ℝ => realPt (a + t * (b - a)) :=
      OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))
    refine ⟨?_, ?_⟩
    · show (Curve.ofFun _).finish = _
      rw [IGBlueprint.Lib.N27_5.finish_ofFun' (cont _ mul _)]
      have : (linePiece a b).run 1 = realPt (a + 1 * (b - a)) :=
        IGBlueprint.Lib.N27_5.finish_ofFun' lc.continuousOn
      show atInfinity _ ((linePiece a b).run 1) = _
      rw [this, one_mul, add_sub_cancel]
      rfl
    · rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (f := atInfinity fun z => z * Complex.I) mul]
      unfold linePiece
      rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun lc.continuousOn]
      rintro ⟨-, ⟨t, -, rfl⟩, q⟩
      have q' : ((a + t * (b - a) : ℝ) : ℂ) * Complex.I = w := OnePoint.coe_injective q
      have := congrArg Complex.re q'
      simp at this
      exact ws.1.ne this
  have runmem : ∀ (c : Curve) (x : ℝ), c.run x ∈ c.trace := by
    intro c x
    by_cases h : x ∈ unitInterval
    · exact ⟨x, h, rfl⟩
    by_cases h0 : x < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [Curve.run, h, h0]
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [Curve.run, h, h0]
  have part : ∀ (c : Curve) (a b : ℝ), (c.part a b).trace ⊆ c.trace := by
    intro c a b
    have pc : Continuous fun t : ℝ => c.run (a + (b - a) * t) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run c).comp (by fun_prop)
    unfold Curve.part
    rw [IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn]
    rintro - ⟨t, -, rfl⟩
    exact runmem c _
  have off0 : pt w ∉ A.trace := fun h => G.off w wg ws (pt w) h 0 (by simp <;> rfl)
  have off : ∀ k : ℤ, pt w ∉ (liftShift A k).trace := by
    intro k h
    unfold liftShift at h
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ (f := atInfinity (deck k)) (dk k)] at h
    obtain ⟨a, ha, q⟩ := h
    obtain ⟨v, rfl, -⟩ := G.inside a ha
    have q' : deck k v = w := OnePoint.coe_injective q
    exact G.off w wg ws _ ha k (by
      rw [← q']
      show deck k v = v + (k : ℂ) * (2 * Real.pi * Complex.I)
      simp [deck, fullTurn]
      ring)
  have joined : ∀ a b : ℝ, ∀ X : Curve, X.start = pt (b * Complex.I) → pt w ∉ X.trace →
      pt w ∉ (((linePiece a b).map (atInfinity (fun z => z * Complex.I))).join X).trace := by
    intro a b X st hX h
    rw [IGBlueprint.Lib.N42_1JoinGeometry.trace_join ((arc a b).1.trans st.symm)] at h
    exact h.elim (arc a b).2 hX
  have st : ∀ k : ℤ, (liftShift A k).start = atInfinity (deck k) A.start := by
    intro k
    show (Curve.ofFun _).start = _
    rw [IGBlueprint.Lib.N4_3Rep.start_ofFun (cont _ (dk k) _)]
    rfl
  obtain ⟨B, hB⟩ := hA
  unfold AnnularCut.pieces
  cases s
  · have As : A.start = pt ((I.force : ℂ) * Complex.I) := (hB.1 true).2.1
    have force := hs
    have s1 : (liftShift A (-1)).start = pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) := by
      rw [st, As]
      show ((deck (-1) ((I.force : ℂ) * Complex.I) : ℂ) : Sph) = _
      congr 1
      simp [deck]
      ring
    have closed : ∀ X : Curve, IsClosed {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ X.trace} := fun X =>
      (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run X)).isClosed.preimage
        (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const))
    have startMem : ∀ X : Curve, X.start ∈ X.trace := by
      exact fun X => runmem X 0
    have mem : ∀ (X : Curve) (y : ℝ), pt ((y : ℂ) * Complex.I) ∈ X.trace → ∀ d : ℝ,
        X.between (pt ((y : ℂ) * Complex.I)) X.finish =
          X.part (X.firstTime {pt ((y : ℂ) * Complex.I)}) d →
        (X.between (pt ((y : ℂ) * Complex.I)) X.finish).start = pt ((y : ℂ) * Complex.I) := by
      intro X y hy d e
      rw [e, IGBlueprint.Lib.N1_1J.part_start]
      exact (IGBlueprint.Lib.N17_2Step.firstTime_spec hy).2
    have u : pt (((I.nearestBase A .right : ℝ) : ℂ) * Complex.I) ∈ (liftShift A (-1)).trace := by
      have e : I.nearestBase A .right = sSup (Icc (I.force - fullTurn) I.driver ∩
          {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ (liftShift A (-1)).trace}) := if_pos rfl
      rw [e]
      refine ((isCompact_Icc.inter_right (closed _)).sSup_mem ⟨I.force - fullTurn, ⟨le_rfl, ?_⟩, ?_⟩).2
      · linarith [force.2]
      · change pt (((I.force - fullTurn : ℝ) : ℂ) * Complex.I) ∈ (liftShift A (-1)).trace
        rw [← s1]; exact startMem _
    have v : pt (((I.nearestBase A .left : ℝ) : ℂ) * Complex.I) ∈ A.trace := by
      have e : I.nearestBase A .left = sInf (Icc I.driver I.force ∩
          {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ A.trace}) := if_neg (by decide)
      rw [e]
      refine ((isCompact_Icc.inter_right (closed _)).sInf_mem ⟨I.force, ⟨?_, le_rfl⟩, ?_⟩).2
      · linarith [force.1]
      · change pt ((I.force : ℂ) * Complex.I) ∈ A.trace
        rw [← As]; exact startMem _
    simp only [Bool.false_eq_true, if_false]
    refine ⟨joined _ _ _ (mem _ _ u _ rfl) fun h => off (-1) (part _ _ _ h),
      joined _ _ _ (mem _ _ v _ rfl) fun h => off0 (part _ _ _ h)⟩
  · have As : A.start = pt ((I.driver : ℂ) * Complex.I) := (hB.1 false).2.1
    simp only [if_true]
    refine ⟨joined _ _ _ As off0, joined _ _ _ ?_ (off 1)⟩
    rw [st, As]
    show ((deck 1 ((I.driver : ℂ) * Complex.I) : ℂ) : Sph) = _
    congr 1
    simp [deck]
    ring

/-! The pockets between the two arcs. `pocket_last` is `last_chamber` of node 78.2. -/

theorem pocket_reach (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ z ∈ I.gap A s, z.re ∈ Ioo 0 I.modulus →
      (∃ b ∈ B.trace, ∃ k : ℤ, z = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) →
      ∃ D ∈ I.disks A s, pt z ∈ D.U := by
  sorry

theorem pocket_stays (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ D ∈ I.disks A s, (chamberPiece I D B).trace ⊆ closure D.U := by
  intro D hD
  have hm : 0 < I.modulus := hI.2.2.2.1
  have G := gap_facts I hI hs A s ⟨B, hB⟩
  obtain ⟨hcomp, hmk, hsub, hen, hlv⟩ := hD
  have off := pieces_off I hs A s G ⟨B, hB⟩
  obtain ⟨β, γ, Lβ, Lγ, gapeq, onB, p, q, edge⟩ := G.lines
  obtain ⟨Bs, Bfin, Bfirst, τ, C⟩ := G.path B hB
  set tr : Set Sph := (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace with htr
  set U0 : Set ℂ := pt ⁻¹' D.U with hU0
  have DU : D.U = pt '' U0 := by
    refine (image_preimage_eq_of_subset fun x hx => ?_).symm
    obtain ⟨y, -, rfl⟩ := hsub hx
    exact ⟨y, rfl⟩
  obtain ⟨z₀, -, hz₀⟩ := hcomp
  have hz : D.U = connectedComponentIn (I.strip \ tr) z₀ := hz₀
  have inD : D.U ⊆ I.strip \ tr := hz ▸ connectedComponentIn_subset _ _
  have stripre : ∀ w : ℂ, pt w ∈ I.strip → w.re ∈ Ioo 0 I.modulus := by
    rintro w ⟨v, hv, e⟩
    exact OnePoint.coe_injective e ▸ hv
  set O : Set ℂ := {w | w.re ∈ Ioo 0 I.modulus} ∩ (pt ⁻¹' tr)ᶜ with hO
  have Oo : IsOpen O := by
    have trc : IsClosed tr := by
      have c : ∀ X : Curve, IsClosed X.trace := fun X =>
        (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run X)).isClosed
      exact (c _).union (c _)
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      (trc.preimage OnePoint.continuous_coe).isOpen_compl
  have U0O : U0 ⊆ O := fun w hw => ⟨stripre w (inD hw).1, (inD hw).2⟩
  have whole : ∀ (y : ℂ) (r : ℝ), Metric.ball y r ⊆ O → (Metric.ball y r ∩ U0).Nonempty →
      Metric.ball y r ⊆ U0 := by
    intro y r hr ⟨w, w1, w2⟩ x hx
    have pc : IsPreconnected (pt '' Metric.ball y r) :=
      (convex_ball y r).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have sub : pt '' Metric.ball y r ⊆ I.strip \ tr := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨⟨v, (hr hv).1, rfl⟩, (hr hv).2⟩
    have w2' : pt w ∈ connectedComponentIn (I.strip \ tr) z₀ := hz ▸ w2
    have := pc.subset_connectedComponentIn (mem_image_of_mem pt w1) sub
    rw [← connectedComponentIn_eq w2', ← hz] at this
    exact this (mem_image_of_mem pt hx)
  have U0o : IsOpen U0 := by
    refine Metric.isOpen_iff.2 fun y hy => ?_
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Oo y (U0O hy)
    exact ⟨r, r0, whole y r hr ⟨y, Metric.mem_ball_self r0, hy⟩⟩
  have U0gap : U0 ⊆ I.gap A s ∩ {z | z.re ∈ Ioo 0 I.modulus} := by
    intro w hw
    obtain ⟨v, hv, e⟩ := hsub hw
    exact ⟨OnePoint.coe_injective e ▸ hv, (U0O hw).1⟩
  have U0b : Bornology.IsBounded U0 := G.bounded.subset U0gap
  have hf : StripChart D.chart (pt '' U0) D.enter D.leave := DU ▸ Classical.epsilon_spec hmk
  obtain ⟨xK, yK, stays⟩ := IGBlueprint.Stays.region_stays hf U0o U0b
  have ne : D.enter ≠ D.leave := by
    intro h
    have p0 : pt 0 ∈ closure half := IGBlueprint.Lib.ExtYu.mem_Hbar_iff.2 (by simp [QuantumZipper.Hbar])
    have := hf.2 p0 IGBlueprint.Lib.N1_1.pole_mem_closure_half (by rw [hf.1.2.1, hf.1.2.2, h])
    exact OnePoint.coe_ne_infty 0 this
  have Kc : IsClosed (pt '' closure U0) := (U0b.isCompact_closure.image OnePoint.continuous_coe).isClosed
  have clD : closure D.U ⊆ pt '' closure U0 := by
    conv_lhs => rw [DU]
    exact closure_minimal (image_mono subset_closure) Kc
  have Dcl : pt '' closure U0 ⊆ closure D.U := by
    conv_rhs => rw [DU]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  -- the walls
  have Sβ := Lβ.sides
  have Sγ := Lγ.sides
  set V : Fin 4 → Set ℂ := ![IGBlueprint.Lib.N29_1.downSet β, IGBlueprint.Lib.N29_1.upSet γ,
    {w | w.re < 0}, {w | I.modulus < w.re}] with hV
  have ubd : ∀ (S : Set ℂ) (g : ℝ → ℂ), (∀ r, ∃ t, r ≤ ‖g t‖ ∧ g t ∈ S) → ¬ Bornology.IsBounded S := by
    intro S g h b
    obtain ⟨r, hr⟩ := b.exists_norm_le
    obtain ⟨t, t1, t2⟩ := h (r + 1)
    linarith [hr _ t2]
  have nI : ∀ t : ℝ, |t| ≤ ‖(t : ℂ) * Complex.I‖ := fun t => by simp
  have Vc : ∀ i, IsPreconnected (V i) := by
    intro i
    fin_cases i
    · exact Sβ.2.2.2.2.2.1
    · exact Sγ.2.2.2.2.1
    · exact (convex_halfSpace_re_lt 0).isPreconnected
    · exact (convex_halfSpace_re_gt I.modulus).isPreconnected
  have Vu : ∀ i, ¬ Bornology.IsBounded (V i) := by
    intro i
    fin_cases i
    · obtain ⟨Y, hY⟩ := Sβ.2.2.2.2.2.2.2
      refine ubd _ (fun r => ((min Y (-r) : ℝ) : ℂ) * Complex.I) fun r => ⟨r, ?_, hY _ (min_le_left _ _)⟩
      refine le_trans ?_ (nI _)
      exact le_trans (le_neg.2 (min_le_right _ _)) (neg_le_abs _)
    · obtain ⟨Y, hY⟩ := Sγ.2.2.2.2.2.2.1
      refine ubd _ (fun r => ((max Y r : ℝ) : ℂ) * Complex.I) fun r => ⟨r, ?_, hY _ (le_max_left _ _)⟩
      exact (le_trans (le_max_right _ _) (le_abs_self _)).trans (nI _)
    · refine ubd _ (fun r => ((-(|r| + 1) : ℝ) : ℂ)) fun r => ⟨r, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        linarith [le_abs_self r]
      · show (((-(|r| + 1) : ℝ) : ℂ)).re < 0
        rw [Complex.ofReal_re]; linarith [abs_nonneg r]
    · refine ubd _ (fun r => ((I.modulus + |r| + 1 : ℝ) : ℂ)) fun r => ⟨r, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith [le_abs_self r]
      · show I.modulus < (((I.modulus + |r| + 1 : ℝ) : ℂ)).re
        rw [Complex.ofReal_re]; linarith [abs_nonneg r]
  have safe : ∀ y : ℂ, y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) →
      y ∈ closure (IGBlueprint.Lib.N29_1.downSet γ) → y.re ∈ Icc 0 I.modulus → ∀ i, y ∉ V i := by
    intro y y1 y2 y3 i h
    fin_cases i
    · obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 y1 _ Sβ.2.1 h
      exact Set.disjoint_left.1 Sβ.2.2.1 w2 w1
    · obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 y2 _ Sγ.1 h
      exact Set.disjoint_left.1 Sγ.2.2.1 w1 w2
    · exact absurd y3.1 (not_le.2 h)
    · exact absurd y3.2 (not_le.2 h)
  have stripcl : closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Icc 0 I.modulus := by
    have e : {z : ℂ | z.re ∈ Ioo 0 I.modulus} = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
  have clfacts : ∀ y ∈ closure U0, y ∈ closure (IGBlueprint.Lib.N29_1.upSet β) ∧
      y ∈ closure (IGBlueprint.Lib.N29_1.downSet γ) ∧ y.re ∈ Icc 0 I.modulus := by
    intro y hy
    refine ⟨closure_mono (fun w hw => ?_) hy, closure_mono (fun w hw => ?_) hy, ?_⟩
    · have h := (U0gap hw).1
      rw [gapeq] at h
      exact h.1
    · have h := (U0gap hw).1
      rw [gapeq] at h
      exact h.2
    · have := closure_mono (fun w hw => (U0gap hw).2) hy
      rwa [stripcl] at this
  have Vd : ∀ i, Disjoint (V i) (closure U0) := fun i =>
    Set.disjoint_left.2 fun y hv hy => safe y (clfacts y hy).1 (clfacts y hy).2.1 (clfacts y hy).2.2 i hv
  have cover : closure U0 \ U0 ⊆ ⋃ i, closure (V i) := by
    rintro y ⟨y1, y2⟩
    obtain ⟨u1, d1, re⟩ := clfacts y y1
    rcases re.1.eq_or_lt with h0 | h0
    · refine mem_iUnion.2 ⟨2, ?_⟩
      show y ∈ closure {w : ℂ | w.re < 0}
      rw [Complex.closure_setOfPred_re_lt]
      exact h0.symm.le
    rcases re.2.eq_or_lt with h1 | h1
    · refine mem_iUnion.2 ⟨3, ?_⟩
      show y ∈ closure {w : ℂ | I.modulus < w.re}
      rw [Complex.closure_setOfPred_lt_re]
      exact h1.symm.le
    have notgap : y ∉ I.gap A s := by
      intro hg
      have yO : y ∈ O := by
        refine ⟨⟨h0, h1⟩, fun h => ?_⟩
        have := off y hg ⟨h0, h1⟩
        exact h.elim this.1 this.2
      obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Oo y yO
      obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 y1 _ Metric.isOpen_ball (Metric.mem_ball_self r0)
      exact y2 (whole y r hr ⟨w, w1, w2⟩ (Metric.mem_ball_self r0))
    rw [gapeq] at notgap
    by_cases h : y ∈ IGBlueprint.Lib.N29_1.upSet β
    · have nd : y ∉ IGBlueprint.Lib.N29_1.downSet γ := fun d => notgap ⟨h, d⟩
      have nu : y ∉ IGBlueprint.Lib.N29_1.upSet γ := fun u => by
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 d1 _ Sγ.1 u
        exact Set.disjoint_left.1 Sγ.2.2.1 w1 w2
      have : y ∈ range γ := by
        by_contra c
        have : y ∈ IGBlueprint.Lib.N29_1.upSet γ ∪ IGBlueprint.Lib.N29_1.downSet γ := by
          rw [Sγ.2.2.2.1]; exact c
        exact this.elim nu nd
      exact mem_iUnion.2 ⟨1, (Lγ.subset_closure_sides this).1⟩
    · have nd : y ∉ IGBlueprint.Lib.N29_1.downSet β := fun d => by
        obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 u1 _ Sβ.2.1 d
        exact Set.disjoint_left.1 Sβ.2.2.1 w2 w1
      have : y ∈ range β := by
        by_contra c
        have : y ∈ IGBlueprint.Lib.N29_1.upSet β ∪ IGBlueprint.Lib.N29_1.downSet β := by
          rw [Sβ.2.2.2.1]; exact c
        exact this.elim h nd
      exact mem_iUnion.2 ⟨0, (Lβ.subset_closure_sides this).2⟩
  -- the moving path
  set W := IGBlueprint.Lib.N77_4.uc B with hW
  have runW : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (W t) := fun t ht => IGBlueprint.Lib.N77_4.run_eq_pt Bfin ht
  have Wsafe : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, W t ∉ V i := fun t ht =>
    safe _ (onB B hB t ht).1 (onB B hB t ht).2 (C.re t ht)
  have enterB := IGBlueprint.Piece.through I hI hs A B s hB D.enter hen
  have te := IGBlueprint.Lib.N17_2Step.firstTime_spec enterB.1
  set t0 := B.firstTime {D.enter} with ht0
  have eK : W t0 ∈ closure U0 := by
    obtain ⟨e, he, q⟩ := xK
    rw [← te.2, runW _ te.1] at q
    exact OnePoint.coe_injective q ▸ he
  have partrun : ∀ a b : ℝ, (B.part a b).trace = (fun r => B.run (a + (b - a) * r)) '' unitInterval := by
    intro a b
    unfold Curve.part
    have pc : Continuous fun t : ℝ => B.run (a + (b - a) * t) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run B).comp (by fun_prop)
    exact IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn
  refine Subset.trans ?_ Dcl
  unfold chamberPiece
  split_ifs with dj
  · have lK : D.leave ∈ closure D.U := Dcl yK
    have lB : D.leave ∈ B.trace := by
      rcases hlv with h | h
      · exact absurd h (Set.disjoint_left.1 dj lK)
      · exact (IGBlueprint.Piece.through I hI hs A B s hB D.leave h.1).1
    have tl := IGBlueprint.Lib.N17_2Step.firstTime_spec lB
    set t1 := B.firstTime {D.leave} with ht1
    have t01 : t1 - t0 ≠ 0 := by
      intro h
      exact ne (by rw [← te.2, ← tl.2, sub_eq_zero.1 h])
    have maps : ∀ r ∈ Icc (0 : ℝ) 1, t0 + (t1 - t0) * r ∈ Icc (0 : ℝ) 1 := by
      intro r hr
      have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem te.1 tl.1 hr
      rwa [smul_eq_mul, mul_comm] at this
    set w : ℝ → ℂ := fun r => W (t0 + (t1 - t0) * r) with hw
    have wc : ContinuousOn w (Icc 0 1) := C.cont.comp (by fun_prop) maps
    have wi : InjOn w (Icc 0 1) := by
      intro a ha b hb h
      exact mul_left_cancel₀ t01 (add_left_cancel (C.inj (maps a ha) (maps b hb) h))
    have w1K : w 1 ∈ closure U0 := by
      obtain ⟨l, hl, q⟩ := yK
      rw [← tl.2, runW _ tl.1] at q
      have : l = w 1 := by
        rw [hw]
        show l = W (t0 + (t1 - t0) * 1)
        rw [mul_one, add_sub_cancel]
        exact OnePoint.coe_injective q
      exact this ▸ hl
    have w0K : w 0 ∈ closure U0 := by
      show W (t0 + (t1 - t0) * 0) ∈ closure U0
      rw [mul_zero, add_zero]; exact eK
    have res := stays V Vc Vu Vd cover w wc wi (fun i =>
      Set.disjoint_left.2 fun y hv ⟨r, hr, e⟩ => Wsafe _ (maps r hr) i (by rw [← e] at hv; exact hv)) w0K w1K
    show (B.part t0 t1).trace ⊆ _
    rw [partrun]
    rintro _ ⟨r, hr, rfl⟩
    show B.run (t0 + (t1 - t0) * r) ∈ _
    rw [runW _ (maps r hr)]
    exact mem_image_of_mem pt (res (mem_image_of_mem w hr))
  · have after : B.after (B.through {D.enter}) = B.part t0 1 := by
      have ex : ∃ c, ∃ t ∈ unitInterval, B.part 0 t = B.through {D.enter} ∧ B.part t 1 = c :=
        ⟨_, t0, te.1, rfl, rfl⟩
      obtain ⟨t, ht, e1, e2⟩ := Classical.epsilon_spec ex
      have f := congrArg Curve.finish e1
      rw [show B.through {D.enter} = B.part 0 t0 from rfl, IGBlueprint.Lib.N1_1J.part_finish,
        IGBlueprint.Lib.N1_1J.part_finish] at f
      rw [Bs ht te.1 f] at e2
      exact e2.symm
    rw [after, partrun]
    obtain ⟨z, z1, zv, zm, ze⟩ := Set.not_disjoint_iff.1 dj
    obtain ⟨z', z'K, z'e⟩ := clD z1
    have z'z : z' = zv := OnePoint.coe_injective (z'e.trans ze.symm)
    subst z'z
    have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have t0lt : t0 < 1 := by
      refine lt_of_le_of_ne te.1.2 fun h => enterB.2 ?_
      rw [← te.2, h, runW _ one]
      exact ⟨_, C.one, rfl⟩
    have lt1 : 0 < 1 - t0 := sub_pos.2 t0lt
    have reW : ∀ t ∈ Icc (0 : ℝ) 1, (W t).re = I.modulus → t = 1 := by
      intro t ht h
      refine le_antisymm ht.2 ?_
      have : B.firstTime (pt '' {z : ℂ | z.re = I.modulus}) ≤ t :=
        csInf_le ⟨0, by
          rintro x (rfl | hx)
          · exact zero_le_one
          · exact hx.1.1⟩ (Or.inr ⟨ht, by rw [runW _ ht]; exact ⟨_, h, rfl⟩⟩)
      rwa [Bfirst] at this
    -- it is enough to follow the path to its end, and then the edge to the point of the chamber
    suffices main : ∀ t ∈ Icc t0 1, W t ∈ closure U0 by
      rintro _ ⟨r, hr, rfl⟩
      have m : t0 + (1 - t0) * r ∈ Icc t0 1 :=
        ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      show B.run (t0 + (1 - t0) * r) ∈ _
      rw [runW _ ⟨te.1.1.trans m.1, m.2⟩]
      exact mem_image_of_mem pt (main _ m)
    intro t ht
    have maps : ∀ r : ℝ, 0 ≤ r → min 1 (t0 + (1 - t0) * r) ∈ Icc (0 : ℝ) 1 := fun r hr =>
      ⟨le_min zero_le_one (add_nonneg te.1.1 (mul_nonneg lt1.le hr)), min_le_left _ _⟩
    by_cases hz : z' = W 1
    · set w : ℝ → ℂ := fun r => W (t0 + (1 - t0) * r) with hw
      have mp : ∀ r ∈ Icc (0 : ℝ) 1, t0 + (1 - t0) * r ∈ Icc (0 : ℝ) 1 := fun r hr =>
        ⟨add_nonneg te.1.1 (mul_nonneg lt1.le hr.1), by nlinarith [hr.2]⟩
      have wc : ContinuousOn w (Icc 0 1) := C.cont.comp (by fun_prop) mp
      have wi : InjOn w (Icc 0 1) := by
        intro a ha b hb h
        exact mul_left_cancel₀ lt1.ne' (add_left_cancel (C.inj (mp a ha) (mp b hb) h))
      have w0K : w 0 ∈ closure U0 := by
        show W (t0 + (1 - t0) * 0) ∈ closure U0
        rw [mul_zero, add_zero]; exact eK
      have w1K : w 1 ∈ closure U0 := by
        show W (t0 + (1 - t0) * 1) ∈ closure U0
        rw [mul_one, add_sub_cancel, ← hz]; exact z'K
      have res := stays V Vc Vu Vd cover w wc wi (fun i =>
        Set.disjoint_left.2 fun y hv ⟨r, hr, e⟩ => Wsafe _ (mp r hr) i (by rw [← e] at hv; exact hv)) w0K w1K
      have r01 : (t - t0) / (1 - t0) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 ht.1) lt1.le, (div_le_one lt1).2 (by linarith [ht.2])⟩
      have := res (mem_image_of_mem w r01)
      change W (t0 + (1 - t0) * ((t - t0) / (1 - t0))) ∈ closure U0 at this
      rwa [mul_div_cancel₀ _ lt1.ne', add_sub_cancel] at this
    · set w : ℝ → ℂ := fun r => W (min 1 (t0 + (1 - t0) * (2 * r))) + (max 0 (2 * r - 1)) • (z' - W 1) with hw
      have w_left : ∀ r ∈ Icc (0 : ℝ) (1 / 2), w r = W (t0 + (1 - t0) * (2 * r)) := by
        intro r hr
        have a : t0 + (1 - t0) * (2 * r) ≤ 1 := by nlinarith [hr.2]
        have b : 2 * r - 1 ≤ 0 := by linarith [hr.2]
        simp only [hw, min_eq_right a, max_eq_left b, zero_smul, add_zero]
      have w_right : ∀ r : ℝ, 1 / 2 ≤ r → w r = W 1 + (2 * r - 1) • (z' - W 1) := by
        intro r hr
        have a : 1 ≤ t0 + (1 - t0) * (2 * r) := by nlinarith
        have b : 0 ≤ 2 * r - 1 := by linarith
        simp only [hw, min_eq_left a, max_eq_right b]
      have wc : ContinuousOn w (Icc 0 1) := by
        refine ContinuousOn.add (C.cont.comp (by fun_prop) fun r hr => ?_) (by fun_prop)
        exact maps _ (by linarith [hr.1])
      have W1 := C.one
      have zre : z'.re = I.modulus := zm
      have segre : ∀ c : ℝ, (W 1 + c • (z' - W 1)).re = I.modulus := by
        intro c
        rw [Complex.add_re, Complex.smul_re, Complex.sub_re, W1, zre, sub_self, smul_zero, add_zero]
      have nz : z' - W 1 ≠ 0 := sub_ne_zero.2 hz
      have mixed : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ 1 / 2 → 1 / 2 < b → w a ≠ w b := by
        intro a ha b hb a2 b2 h
        rw [w_left a ⟨ha.1, a2⟩, w_right b b2.le] at h
        have m : t0 + (1 - t0) * (2 * a) ∈ Icc (0 : ℝ) 1 :=
          ⟨add_nonneg te.1.1 (mul_nonneg lt1.le (by linarith [ha.1])), by nlinarith⟩
        have := reW _ m (by rw [h]; exact segre _)
        rw [this] at h
        have : (2 * b - 1) • (z' - W 1) = 0 := by
          have := congrArg (fun x => x - W 1) h
          simpa using this.symm
        rcases smul_eq_zero.1 this with h | h
        · linarith
        · exact nz h
      have wi : InjOn w (Icc 0 1) := by
        intro a ha b hb h
        rcases le_or_gt a (1 / 2) with a2 | a2 <;> rcases le_or_gt b (1 / 2) with b2 | b2
        · rw [w_left a ⟨ha.1, a2⟩, w_left b ⟨hb.1, b2⟩] at h
          have mp : ∀ r ∈ Icc (0 : ℝ) (1 / 2), t0 + (1 - t0) * (2 * r) ∈ Icc (0 : ℝ) 1 := fun r hr =>
            ⟨add_nonneg te.1.1 (mul_nonneg lt1.le (by linarith [hr.1])), by nlinarith [hr.2]⟩
          have := mul_left_cancel₀ lt1.ne' (add_left_cancel (C.inj (mp a ⟨ha.1, a2⟩) (mp b ⟨hb.1, b2⟩) h))
          linarith
        · exact absurd h (mixed a ha b hb a2 b2)
        · exact absurd h.symm (mixed b hb a ha b2 a2)
        · rw [w_right a a2.le, w_right b b2.le] at h
          have := smul_left_injective ℝ nz (add_left_cancel h)
          linarith
      have w0K : w 0 ∈ closure U0 := by
        rw [w_left 0 ⟨le_rfl, by norm_num⟩, mul_zero, mul_zero, add_zero]; exact eK
      have w1K : w 1 ∈ closure U0 := by
        rw [w_right 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_smul, add_sub_cancel]
        exact z'K
      have wd : ∀ i, Disjoint (V i) (w '' Icc 0 1) := by
        intro i
        refine Set.disjoint_left.2 fun y hv ⟨r, hr, e⟩ => ?_
        subst e
        rcases le_or_gt r (1 / 2) with r2 | r2
        · rw [w_left r ⟨hr.1, r2⟩] at hv
          exact Wsafe _ ⟨add_nonneg te.1.1 (mul_nonneg lt1.le (by linarith [hr.1])), by nlinarith⟩ i hv
        · rw [w_right r r2.le] at hv
          set c : ℝ := 2 * r - 1 with hc
          have c0 : 0 ≤ c := by rw [hc]; linarith
          have c1 : c ≤ 1 := by rw [hc]; linarith [hr.2]
          have im : (W 1 + c • (z' - W 1)).im = (1 - c) * (W 1).im + c * z'.im := by
            rw [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]; ring
          have e1 := edge (W 1) W1
          have e2 := edge z' zre
          have a := onB B hB 1 one
          have b := clfacts z' z'K
          have p1 := e1.1.1 a.1
          have p2 := e2.1.1 b.1
          have q1 := e1.2.1 a.2
          have q2 := e2.2.1 b.2.1
          have e3 := edge _ (segre c)
          refine safe _ (e3.1.2 ?_) (e3.2.2 ?_) (by rw [segre]; exact ⟨hm.le, le_rfl⟩) i hv
          · rw [im]; nlinarith [mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 c1), mul_le_mul_of_nonneg_left p2 c0]
          · rw [im]; nlinarith [mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 c1), mul_le_mul_of_nonneg_left q2 c0]
      have res := stays V Vc Vu Vd cover w wc wi wd w0K w1K
      have r01 : (t - t0) / (1 - t0) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 ht.1) lt1.le, (div_le_one lt1).2 (by linarith [ht.2])⟩
      have half : (t - t0) / (1 - t0) / 2 ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨by linarith [r01.1], by linarith [r01.2]⟩
      have := res (mem_image_of_mem w (⟨half.1, half.2.trans (by norm_num)⟩ : _ ∈ Icc (0 : ℝ) 1))
      rw [w_left _ half, show 2 * ((t - t0) / (1 - t0) / 2) = (t - t0) / (1 - t0) by ring,
        mul_div_cancel₀ _ lt1.ne', add_sub_cancel] at this
      exact this

/-- The times at which the moving path is in a chamber lie between its two pinches. -/
theorem pocket_time (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) (D : Chamber) (hD : D ∈ I.disks A s) :
    D.enter ∈ B.trace ∧ (Disjoint (closure D.U) I.oneEdge → D.leave ∈ B.trace) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, B.run t ∈ D.U → B.firstTime {D.enter} ≤ t ∧
        (Disjoint (closure D.U) I.oneEdge → t ≤ B.firstTime {D.leave}) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have o : I.ordered (if s then (A, B) else (B, A)) := hB
  obtain ⟨-, ⟨f, ch⟩, -, ent, lv⟩ : IsComp (I.strip \ ((I.pieces A s).1.trace ∪
      (I.pieces A s).2.trace)) D.U ∧ D.marked ∧ D.U ⊆ pt '' I.gap A s ∧
      D.enter ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
      (D.leave ∈ I.oneEdge ∨ D.leave ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
        (I.pieces A s).1.firstTime {D.enter} < (I.pieces A s).1.firstTime {D.leave}) :=
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2⟩
  have pa := fun q hq => IGBlueprint.PassesProof.passes_at I hI hs A B s o q hq
  have leave_near : D.leave ∈ closure D.U := by
    obtain ⟨⟨⟨⟨hu, fc⟩, -, fy⟩, -⟩⟩ := And.intro ch trivial
    have pm : (pole : Sph) ∈ closure half := IGBlueprint.Lib.N1_1.pole_mem_closure_half
    rw [← hu.2.2.1.image_eq, ← fy]
    exact fc.image_closure (mem_image_of_mem f pm)
  have pinch : Disjoint (closure D.U) I.oneEdge →
      D.leave ∈ (I.pieces A s).1.trace ∩ (I.pieces A s).2.trace ∧
        (I.pieces A s).1.firstTime {D.enter} < (I.pieces A s).1.firstTime {D.leave} := fun dis =>
    lv.resolve_left (fun h => Set.disjoint_left.1 dis leave_near h)
  refine ⟨(pa _ ent).1, fun dis => (pa _ (pinch dis).1).1, fun t ht tU => ?_⟩
  by_cases triv : ¬ Disjoint (closure D.U) I.oneEdge ∧ D.enter = I.start s
  · refine ⟨?_, fun dis => absurd dis triv.1⟩
    have p : B.Simple ∧ B.start = I.start s := by
      cases s
      · exact ⟨(o.1 false).1, (o.1 false).2.1⟩
      · exact ⟨(o.1 true).1, (o.1 true).2.1⟩
    have st := p.2
    have zB : D.enter ∈ B.trace := (pa _ ent).1
    obtain ⟨tI, te⟩ := IGBlueprint.Lib.N17_2Step.firstTime_spec zB
    have : B.firstTime {D.enter} = 0 :=
      p.1 tI (left_mem_Icc.2 zero_le_one) (te.trans (triv.2.trans st.symm))
    rw [this]
    exact ht.1
  have ne : Disjoint (closure D.U) I.oneEdge ∨ D.enter ≠ I.start s := by
    by_cases d : Disjoint (closure D.U) I.oneEdge
    · exact Or.inl d
    · exact Or.inr fun e => triv ⟨d, e⟩
  obtain ⟨F, b, c, h0, h1, Pb, Pc, ⟨σ, hX⟩, hb, hc, eB, eC, st, Vb, Vc', Vc⟩ :=
    IGBlueprint.Piece.ChamberTime.chamber_lines I hI hs A B s o D hD ne
  have Lb := Pb.toCross.properLine hm
  have Lc := Pc.toCross.properLine hm
  have Lx := (hX.cross hm).properLine hm
  have l1 := IGBlueprint.Lib.N29_5Fin.below_of_down Lb Lx hb
  have l2 := IGBlueprint.Lib.N29_5Fin.below_of_up Lx Lc hc
  have l3 : IGBlueprint.Lib.N29_5Fin.Below (IGBlueprint.Piece.N77_4.extPath b)
      (IGBlueprint.Piece.N77_4.extPath c) := ⟨l1.1.trans l2.1, l2.2.trans l1.2⟩
  have ptinj : Function.Injective pt := OnePoint.coe_injective
  have popen : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap
  have pcont : Continuous pt := OnePoint.continuous_coe
  have Vcl : ∀ w : ℂ, pt w ∈ closure D.U → w ∈ closure (pt ⁻¹' D.U) := fun w hw => by
    rw [← popen.preimage_closure_eq_closure_preimage pcont]
    exact hw
  have run : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (IGBlueprint.Piece.N77_4.extPath
      (IGBlueprint.Piece.N77_4.uc B) t) := fun t ht => by
    rw [hX.run ht, IGBlueprint.Piece.N77_4.extPath_mid _ ht]
  have onarc : ∀ (d : ℝ → ℂ) (z : Sph), z ∈ pt '' (d '' Icc 0 1) →
      ∃ s ∈ Icc (0 : ℝ) 1, z = pt (IGBlueprint.Piece.N77_4.extPath d s) := by
    rintro d z ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by rw [IGBlueprint.Piece.N77_4.extPath_mid _ hs]⟩
  have onX : ∀ z ∈ B.trace, ∃ s ∈ Icc (0 : ℝ) 1,
      z = pt (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc B) s) := by
    intro z hz
    rw [hX.trace] at hz
    exact onarc _ z hz
  have time : ∀ (z : Sph) (a : ℝ), z ∈ B.trace → a ∈ Icc (0 : ℝ) 1 →
      z = pt (IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc B) a) →
      B.firstTime {z} = a := by
    intro z a hz ha e
    obtain ⟨tI, te⟩ := IGBlueprint.Lib.N17_2Step.firstTime_spec hz
    exact hX.simple tI ha (te.trans (e.trans (run a ha).symm))
  set z := IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc B) t with hz
  have zV : z ∈ pt ⁻¹' D.U := by
    show pt z ∈ D.U
    rw [hz, ← run t ht]
    exact tU
  -- the opening pinch
  obtain ⟨sq, sqI, eq1⟩ := onarc b D.enter (eB ▸ ent.1)
  obtain ⟨tq, tqI, eq2⟩ := onarc c D.enter (eC ▸ ent.2)
  obtain ⟨aq, aqI, eq3⟩ := onX _ (pa _ ent).1
  have hq : IGBlueprint.Piece.N77_4.extPath b sq = IGBlueprint.Piece.N77_4.extPath c tq :=
    ptinj (eq1.symm.trans eq2)
  have cq : IGBlueprint.Piece.N77_4.extPath (IGBlueprint.Piece.N77_4.uc B) aq =
      IGBlueprint.Piece.N77_4.extPath b sq := ptinj (eq3.symm.trans eq1)
  have qV : IGBlueprint.Piece.N77_4.extPath b sq ∈ closure (pt ⁻¹' D.U) :=
    Vcl _ (eq1 ▸ (IGBlueprint.Piece.N78_LastChamber.disk_model ch).2)
  rw [time _ aq (pa _ ent).1 aqI eq3]
  by_cases dis : Disjoint (closure D.U) I.oneEdge
  · obtain ⟨lp, lt0⟩ := pinch dis
    obtain ⟨sl, slI, el1⟩ := onarc b D.leave (eB ▸ lp.1)
    obtain ⟨tl, tlI, el2⟩ := onarc c D.leave (eC ▸ lp.2)
    obtain ⟨al, alI, el3⟩ := onX _ (pa _ lp).1
    have lt : sq < sl := by
      refine IGBlueprint.Piece.order_of_times (B := (I.pieces A s).1) (g := fun t => pt (b t))
        (pcont.comp_continuousOn Pb.cont) (fun x hx y hy e => Pb.inj hx hy (ptinj e))
        (by rw [eB, image_image]) (by rw [st, Pb.zero]) sqI slI ?_
      rw [← IGBlueprint.Piece.N77_4.extPath_mid b sqI, ← IGBlueprint.Piece.N77_4.extPath_mid b slI,
        ← eq1, ← el1]
      exact lt0
    have := IGBlueprint.Piece.ChamberTime.between_two Lb Lc Lx l1 l2 l3 Vc Vb Vc' zV (hz.symm)
      qV (Vcl _ (el1 ▸ leave_near)) rfl hq.symm cq rfl (ptinj (el2.symm.trans el1))
      (ptinj (el3.symm.trans el1)) lt
    exact ⟨this.1, fun _ => by rw [time _ al (pa _ lp).1 alI el3]; exact this.2⟩
  · refine ⟨?_, fun d => absurd d dis⟩
    obtain ⟨_, hwU, w, wm, rfl⟩ := Set.not_disjoint_iff.1 dis
    have off : (IGBlueprint.Piece.N77_4.extPath b sq).re ≠ I.modulus := fun h =>
      (pa _ ent).2 (eq1 ▸ ⟨_, h, rfl⟩)
    have before : ∀ (d : ℝ → ℂ) (F' h' s : ℝ),
        IGBlueprint.Piece.N78_LastChamber.Path I.modulus F' h' d → s ∈ Icc (0 : ℝ) 1 →
        (IGBlueprint.Piece.N77_4.extPath d s).re ≠ I.modulus →
        ∃ r < I.modulus, ∀ t ≤ s, (IGBlueprint.Piece.N77_4.extPath d t).re ≤ r := by
      intro d F' h' s Pd sI off
      have cont : Continuous (IGBlueprint.Piece.N77_4.extPath d) :=
        ((Pd.toCross.properLine hm).1)
      have low : ∀ t ≤ (0 : ℝ), (IGBlueprint.Piece.N77_4.extPath d t).re ≤ 0 := by
        intro t t0
        rcases t0.eq_or_lt with rfl | t0
        · rw [IGBlueprint.Piece.N77_4.extPath_mid d (left_mem_Icc.2 zero_le_one), Pd.zero]
          simp
        rw [IGBlueprint.Piece.N77_4.extPath_left d t0.le, Pd.zero]
        simp [t0.le]
      obtain ⟨u, hu, mx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_isMaxOn
        (nonempty_Icc.2 sI.1) (Complex.continuous_re.comp cont).continuousOn
      have uI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans sI.2⟩
      have um : (IGBlueprint.Piece.N77_4.extPath d u).re < I.modulus := by
        rw [IGBlueprint.Piece.N77_4.extPath_mid d uI]
        refine lt_of_le_of_ne (Pd.re u uI).2 fun e => off ?_
        have u1 := Pd.far u uI e
        have s1 : s = 1 := le_antisymm sI.2 (u1 ▸ hu.2)
        rw [s1, IGBlueprint.Piece.N77_4.extPath_mid d (right_mem_Icc.2 zero_le_one), ← u1]
        exact e
      refine ⟨max 0 (IGBlueprint.Piece.N77_4.extPath d u).re, max_lt hm um, fun t ts => ?_⟩
      rcases le_total t 0 with t0 | t0
      · exact (low t t0).trans (le_max_left _ _)
      exact (mx ⟨t0, ts⟩).trans (le_max_right _ _)
    obtain ⟨r1, r1m, br⟩ := before b F h0 sq Pb sqI off
    obtain ⟨r2, r2m, cr⟩ := before c F h1 tq Pc tqI (hq ▸ off)
    exact IGBlueprint.Piece.ChamberTime.after_one Lb Lc Lx l1 l2 l3 Vc Vb Vc' zV (hz.symm)
      qV (Vcl w hwU) (r := max r1 r2) rfl hq.symm cq (fun t ht => (br t ht).trans (le_max_left _ _))
      (fun t ht => (cr t ht).trans (le_max_right _ _)) (by rw [wm]; exact max_lt r1m r2m)

theorem chamberPiece_mem (I : AnnularCut) (B : Curve) (Bs : B.Simple) (D : Chamber)
    (te : D.enter ∈ B.trace) (tl : Disjoint (closure D.U) I.oneEdge → D.leave ∈ B.trace)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (lo : B.firstTime {D.enter} ≤ t)
    (hi : Disjoint (closure D.U) I.oneEdge → t ≤ B.firstTime {D.leave}) :
    B.run t ∈ (chamberPiece I D B).trace := by
  have inPart : ∀ a b : ℝ, a ≤ t → t ≤ b → B.run t ∈ (B.part a b).trace := by
    intro a b la lb
    have pc : Continuous fun u : ℝ => B.run (a + (b - a) * u) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run B).comp (by fun_prop)
    have tr : (B.part a b).trace = (fun u => B.run (a + (b - a) * u)) '' Icc 0 1 := by
      unfold Curve.part
      exact IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn
    rw [tr]
    rcases (la.trans lb).eq_or_lt with h | h
    · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
      show B.run (a + (b - a) * 0) = B.run t
      rw [mul_zero, add_zero]
      exact congrArg _ (le_antisymm la (h ▸ lb))
    · have d : 0 < b - a := sub_pos.2 h
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (sub_nonneg.2 la) d.le,
        (div_le_one d).2 (by linarith)⟩, ?_⟩
      show B.run (a + (b - a) * ((t - a) / (b - a))) = B.run t
      rw [mul_div_cancel₀ _ d.ne', add_sub_cancel]
  unfold chamberPiece
  split_ifs with dj
  · exact inPart _ _ lo (hi dj)
  · rw [IGBlueprint.Lib.N14_1.after_through_simple Bs]
    exact inPart _ _ lo ht.2

theorem chamberPiece_sub (I : AnnularCut) (B : Curve) (Bs : B.Simple) (D : Chamber) :
    (chamberPiece I D B).trace ⊆ B.trace := by
  have sub : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, (B.part a b).trace ⊆ B.trace := by
    intro a ha b hb
    have pc : Continuous fun u : ℝ => B.run (a + (b - a) * u) :=
      (IGBlueprint.Lib.N17_2Window.continuous_run B).comp (by fun_prop)
    have tr : (B.part a b).trace = (fun u => B.run (a + (b - a) * u)) '' Icc 0 1 := by
      unfold Curve.part
      exact IGBlueprint.Lib.N30_2Trace.trace_ofFun pc.continuousOn
    rw [tr]
    rintro _ ⟨u, hu, rfl⟩
    have m : a + (b - a) * u ∈ Icc (0 : ℝ) 1 := by
      have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ha hb hu
      rwa [smul_eq_mul, mul_comm] at this
    exact mem_image_of_mem _ m
  have ft : ∀ Z : Set Sph, B.firstTime Z ∈ Icc (0 : ℝ) 1 := fun Z =>
    ⟨IGBlueprint.Lib.N2_9.firstTime_nonneg B Z, IGBlueprint.Lib.N2_9.firstTime_le_one B Z⟩
  unfold chamberPiece
  split_ifs with dj
  · exact sub _ (ft _) _ (ft _)
  · rw [IGBlueprint.Lib.N14_1.after_through_simple Bs]
    exact sub _ (ft _) 1 (right_mem_Icc.2 zero_le_one)

theorem pocket_meets (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ D ∈ I.disks A s, ∀ w : ℂ, pt w ∈ D.U →
      ((∃ b ∈ B.trace, ∃ k : ℤ, w = value b + (k : ℂ) * (2 * Real.pi * Complex.I)) ↔
        pt w ∈ (chamberPiece I D B).trace) := by
  intro D hD w hw
  have G := gap_facts I hI hs A s ⟨B, hB⟩
  obtain ⟨Bs, Bfin, -⟩ := G.path B hB
  constructor
  · rintro ⟨b, hb, k, e⟩
    obtain ⟨t, ht, rfl⟩ := hb
    have wg : w ∈ I.gap A s := by
      obtain ⟨v, hv, e'⟩ := hD.2.2.1 hw
      exact OnePoint.coe_injective e' ▸ hv
    have k0 : k = 0 := G.apart B hB t ht k (by
      rw [show IGBlueprint.Lib.N77_4.uc B t = value (B.run t) from rfl, ← e]; exact wg)
    have bw : B.run t = pt w := by
      rw [e, k0]
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact IGBlueprint.Lib.N77_4.run_eq_pt Bfin ht
    obtain ⟨te, tl, time⟩ := pocket_time I hI hs A s hA B hB D hD
    have q := time t ht (bw ▸ hw)
    exact bw ▸ chamberPiece_mem I B Bs D te tl t ht q.1 q.2
  · intro h
    have hb := chamberPiece_sub I B Bs D h
    exact ⟨pt w, hb, 0, by simp <;> rfl⟩

theorem pocket_last (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A X : Curve) (s : Bool)
    (h : I.crossing (if s then (A, X) else (X, A))) (D D' : Chamber) (hD : D ∈ I.disks A s) (hD' : D' ∈ I.disks A s)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) (e' : (closure D'.U ∩ I.oneEdge).Nonempty) :
    D.U = D'.U ∧ D.enter = D'.enter :=
  IGBlueprint.Root782.last_chamber I hI hs A X s h D D' hD hD' e e'

theorem pocket_before (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) (B : Curve)
    (hB : I.ordered (if s then (A, B) else (B, A))) :
    ∀ D ∈ I.disks A s, Disjoint (closure D.U) I.oneEdge → ∀ D0 ∈ I.disks A s,
      (closure D0.U ∩ I.oneEdge).Nonempty →
      D.piece (B.through {D0.enter}) = D.piece B ∧ (D.piece B).trace ⊆ closure D.U := by
  sorry

theorem pocket_facts (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) : PocketFacts I A s := by
  obtain ⟨X, hX⟩ := hA
  exact
    { reach := fun B hB => pocket_reach I hI hs A s ⟨X, hX⟩ B hB
      stays := fun B hB => pocket_stays I hI hs A s ⟨X, hX⟩ B hB
      meets := fun B hB => pocket_meets I hI hs A s ⟨X, hX⟩ B hB
      last := fun D hD D' hD' e e' => pocket_last I hI hs A X s hX D D' hD hD' e e'
      before := fun B hB => pocket_before I hI hs A s ⟨X, hX⟩ B hB }

theorem chamber_geometry (I : AnnularCut) (hI : I.marked) (hs : I.separated) (A : Curve) (s : Bool)
    (hA : ∃ B, I.crossing (if s then (A, B) else (B, A))) : ChamberGeometry I A s := by
  have hA' : ∃ B, I.ordered (if s then (A, B) else (B, A)) := hA.imp fun _ h => h.1
  have G := gap_facts I hI hs A s hA'
  exact chamber_geometry_of I hI A s G (pocket_facts I hI hs A s hA) (pieces_off I hs A s G hA')

set_option maxHeartbeats 800000 in
/-- F2: the pieces of the moving path in the chambers, one chamber for each domain, are independent chordal curves. -/
theorem chamber_laws (I : AnnularCut) (p : PairParameters) (hp : p.good) (A : Curve) (s : Bool)
    (G : ChamberGeometry I A s) (ν : Measure Curve) [IsProbabilityMeasure ν] (h : FlowPart I p A s ν) :
    ∃ (ι : Type) (_ : Countable ι) (D : ι → Chamber) (w : ι → Word) (X : ι → Curve → Curve),
      (∀ i, D i ∈ I.disks A s) ∧ (∀ E ∈ I.disks A s, ∃ i, (D i).U = E.U) ∧
      Pairwise (fun i j => (D i).U ≠ (D j).U) ∧ (∀ i, (w i).ready) ∧
      (∀ i, (Disjoint (closure (D i).U) I.oneEdge ∧ w i = I.word p s A (D i)) ∨
        ((closure (D i).U ∩ I.oneEdge).Nonempty ∧ I.terminalWord p s A (D i) (w i))) ∧
      (∀ i, Measurable (X i)) ∧ iIndepFun X ν ∧
      (∀ i, ν.map (X i) = (paired p.q (w i)).map (fun x => x.1.through (cellStop I (D i)))) ∧
      ∀ i, ∀ᵐ B ∂ν, X i B = cellPiece I (D i) B := by
  classical
  have hq : 0 < p.q := hp.1.1
  obtain ⟨⟨Gf, hGf, hind⟩, ⟨D0, hD0, e0, w0, hw0, hgiv⟩, -, hord⟩ := h
  have hcount : Countable ((fun D : Chamber => D.U) '' I.disks A s) := G.countable.to_subtype
  have hex : ∀ i : (fun D : Chamber => D.U) '' I.disks A s, ∃ E ∈ I.disks A s, E.U = i.1 := fun i => i.2
  set Dc : (fun D : Chamber => D.U) '' I.disks A s → Chamber :=
    fun i => if i.1 = D0.U then D0 else (hex i).choose with hDc
  have Dmem : ∀ i, Dc i ∈ I.disks A s := by
    intro i
    by_cases k : i.1 = D0.U
    · simp only [hDc, if_pos k]; exact hD0
    · simp only [hDc, if_neg k]; exact (hex i).choose_spec.1
  have DU : ∀ i, (Dc i).U = i.1 := by
    intro i
    by_cases k : i.1 = D0.U
    · simp only [hDc, if_pos k]; exact k.symm
    · simp only [hDc, if_neg k]; exact (hex i).choose_spec.2
  set Q : (fun D : Chamber => D.U) '' I.disks A s → Prop := fun i => Disjoint (closure (Dc i).U) I.oneEdge with hQ
  have term : ∀ i, ¬ Q i → Dc i = D0 := by
    intro i k
    have ne : (closure (Dc i).U ∩ I.oneEdge).Nonempty := not_disjoint_iff_nonempty_inter.1 k
    have e := (G.last _ (Dmem i) _ hD0 ne e0).1
    have : i.1 = D0.U := (DU i).symm.trans e
    simp only [hDc, if_pos this]
  have not0 : ∀ i, Q i → i.1 ≠ D0.U := by
    intro i k he
    have : Dc i = D0 := by simp only [hDc, if_pos he]
    simp only [hQ, this] at k
    exact (not_disjoint_iff_nonempty_inter.2 e0) k
  set w : (fun D : Chamber => D.U) '' I.disks A s → Word :=
    fun i => if Q i then I.word p s A (Dc i) else w0 with hw
  have wr : ∀ i, (w i).ready := by
    intro i
    by_cases k : Q i
    · simp only [hw, if_pos k]
      have o : (I.word p s A (Dc i)).ordered := (hGf (Dc i) ⟨Dmem i, k⟩).1
      exact IGBlueprint.Lib.N5_2Fin.ready_of_cum o (fun side => word_gt p hp s I A (Dc i) side le_rfl)
    · simp only [hw, if_neg k]; exact hw0.1
  -- the chart of the last chamber
  set f0 := D0.chart with hf0
  have h0 : StripChart f0 D0.U D0.enter D0.leave := Classical.epsilon_spec hD0.2.1
  set K : Set Sph := closure half with hK
  set L : Set Sph := f0 '' K with hL
  set g0 := InverseOn f0 K with hg0
  have hKc : IsCompact K := isClosed_closure.isCompact
  have hLc : IsCompact L := hKc.image_of_continuousOn h0.1.1.2
  have hLU : L = closure D0.U := chart_image hD0.2.1
  have mT1 : Measurable (IGBlueprint.Lib.N14_4.mapOnTrace K f0) :=
    IGBlueprint.Lib.N14_4.measurable_mapOnTrace hKc h0.1.1.2
  have mT0 : Measurable (IGBlueprint.Lib.N14_4.mapOnTrace L g0) :=
    IGBlueprint.Lib.N14_4.measurable_mapOnTrace hLc (IGBlueprint.Lib.N14_1.continuousOn_inverseOn hKc h0.1.1.2 h0.2)
  set V : Set Sph := L ∩ (I.oneEdge ∪ {pole}) with hV
  have closedOne : IsClosed (I.oneEdge ∪ {pole}) := by
    have e : I.oneEdge ∪ {pole} =
        ((↑) '' {z : ℂ | z.re = I.modulus} : Set Sph) ∪ {OnePoint.infty} := rfl
    refine (OnePoint.isClosed_iff_of_mem (Or.inr rfl)).2 ?_
    have e : ((↑) : ℂ → Sph) ⁻¹' (I.oneEdge ∪ {pole}) = {z : ℂ | z.re = I.modulus} := by
      ext z
      constructor
      · rintro (⟨w, hw, e⟩ | e)
        · rw [mem_setOf_eq, ← OnePoint.coe_injective e]; exact hw
        · exact absurd e (OnePoint.coe_ne_infty z)
      · exact fun h => Or.inl ⟨z, h, rfl⟩
    rw [e]
    exact isClosed_eq Complex.continuous_re continuous_const
  have Vc : IsClosed V := hLc.isClosed.inter closedOne
  have hstop : cellStop I D0 = g0 '' (L ∩ I.oneEdge) := by
    unfold cellStop; rw [← hf0, ← hK, ← hg0, hLU]
  have poleL : pole ∉ L := hLU ▸ G.nopole D0 hD0
  have hVL : V = L ∩ I.oneEdge := by
    ext x
    refine ⟨fun hx => ⟨hx.1, hx.2.resolve_right fun k => ?_⟩, fun hx => ⟨hx.1, Or.inl hx.2⟩⟩
    exact poleL (mem_singleton_iff.1 k ▸ hx.1)
  have Sc : IsClosed (cellStop I D0) := by
    rw [hstop, ← hVL]
    exact ((hLc.inter_right closedOne).image_of_continuousOn
      ((IGBlueprint.Lib.N14_1.continuousOn_inverseOn hKc h0.1.1.2 h0.2).mono inter_subset_left)).isClosed
  set F : Measure Curve := (inChart D0.chart (chordal p.q w0)).map (fun B => B.through I.oneEdge) with hF
  have w0o : w0.ordered := hw0.1.1
  have hch : ∀ᵐ c ∂chordal p.q w0, c.trace ⊆ K := IGBlueprint.Lib.N3_2.ae_trace hq w0o
  have mthV : Measurable (fun c : Curve => c.through V) := IGBlueprint.Lib.N2_9.measurable_through Vc
  have mthS : Measurable (fun c : Curve => c.through (cellStop I D0)) :=
    IGBlueprint.Lib.N2_9.measurable_through Sc
  -- the law of the part after the last entrance
  have e1 : inChart D0.chart (chordal p.q w0) = (chordal p.q w0).map (IGBlueprint.Lib.N14_4.mapOnTrace K f0) := by
    refine Measure.map_congr ?_
    filter_upwards [hch] with c hc
    exact (IGBlueprint.Lib.N14_4.mapOnTrace_apply hc).symm
  have trL : ∀ c : Curve, c.trace ⊆ K → (IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).trace ⊆ L := by
    intro c hc
    rw [IGBlueprint.Lib.N14_4.mapOnTrace_apply hc,
      IGBlueprint.E3.ThroughMap.map_trace (h0.1.1.2.mono hc)]
    exact image_mono hc
  have thsub : ∀ (c : Curve) (E : Set Sph), (c.through E).trace ⊆ c.trace := fun c E =>
    (IGBlueprint.Lib.N15_3G1Cut.trace_through_subset c E).trans
      (image_mono (Icc_subset_Icc le_rfl (IGBlueprint.Lib.N15_3G1Cut.firstTime_mem c E).2))
  have thr : ∀ c' : Curve, c'.trace ⊆ L → c'.through I.oneEdge = c'.through V := by
    intro c' hc'
    have : c'.firstTime I.oneEdge = c'.firstTime V := by
      unfold Curve.firstTime
      congr 1
      ext t
      simp only [mem_insert_iff, mem_setOf_eq]
      refine or_congr_right (and_congr_right fun ht => ?_)
      rw [hVL]
      exact ⟨fun k => ⟨hc' ⟨t, ht, rfl⟩, k⟩, fun k => k.2⟩
    unfold Curve.through; rw [this]
  have hF2 : F = (chordal p.q w0).map (fun c => (IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V) := by
    rw [hF, e1]
    have e2 : (fun B : Curve => B.through I.oneEdge) =ᵐ[(chordal p.q w0).map (IGBlueprint.Lib.N14_4.mapOnTrace K f0)]
        fun B => B.through V := by
      have m : MeasurableSet {c : Curve | c.trace ⊆ L} :=
        (IGBlueprint.Lib.N17_2Chart.isClosed_traceIn hLc.isClosed).measurableSet
      have : ∀ᵐ c' ∂(chordal p.q w0).map (IGBlueprint.Lib.N14_4.mapOnTrace K f0), c'.trace ⊆ L :=
        (ae_map_iff mT1.aemeasurable m).2 (hch.mono trL)
      exact this.mono fun c' hc' => thr c' hc'
    rw [Measure.map_congr e2, Measure.map_map mthV mT1]
    rfl
  have hprobF : ∀ᵐ x ∂ν.map (fun B => B.through {D0.enter}), IsProbabilityMeasure F := hgiv.2.2.2.1
  have mpast : AEMeasurable (fun B : Curve => B.through {D0.enter}) ν := hgiv.1
  have mafter : AEMeasurable (fun B : Curve => B.after (B.through {D0.enter})) ν := hgiv.2.1
  have : IsProbabilityMeasure (ν.map (fun B => B.through {D0.enter})) := (Measure.isProbabilityMeasure_map_iff mpast).2 inferInstance
  have Fp : IsProbabilityMeasure F := hprobF.exists.choose_spec
  have hrect : ∀ (a b : Set Curve), MeasurableSet a → MeasurableSet b →
      ν {B | B.through {D0.enter} ∈ a ∧ B.after (B.through {D0.enter}) ∈ b} =
        F b * ν ((fun B => B.through {D0.enter}) ⁻¹' a) := by
    intro a b ha hb
    rw [hgiv.2.2.2.2 a b ha hb, lintegral_const, Measure.restrict_apply_univ]
  have lawafter : ν.map (fun B => B.after (B.through {D0.enter})) = F := by
    refine Measure.ext fun b hb => ?_
    have := hrect univ b MeasurableSet.univ hb
    simp only [mem_univ, true_and, preimage_univ, measure_univ, mul_one] at this
    rw [Measure.map_apply_of_aemeasurable mafter hb]
    exact this
  have afterL : ∀ᵐ B ∂ν, (B.after (B.through {D0.enter})).trace ⊆ L := by
    have m : MeasurableSet {c : Curve | c.trace ⊆ L} :=
      (IGBlueprint.Lib.N17_2Chart.isClosed_traceIn hLc.isClosed).measurableSet
    have : ∀ᵐ c ∂F, c.trace ⊆ L := by
      have mm : AEMeasurable (fun c : Curve => (IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V)
          (chordal p.q w0) := (mthV.comp mT1).aemeasurable
      rw [hF2, ae_map_iff mm m]
      filter_upwards [hch] with c hc
      exact (thsub _ _).trans (trL c hc)
    rw [← lawafter] at this
    exact ae_of_ae_map mafter this
  -- the pieces
  set Y : (fun D : Chamber => D.U) '' I.disks A s → Curve → Curve := fun i B =>
    if Q i then graphPath p.q (w i) (Gf (Dc i) B)
    else IGBlueprint.Lib.N14_4.mapOnTrace L g0 (B.after (B.through {D0.enter})) with hY
  have mgraph : ∀ i, Measurable (graphPath p.q (w i)) := fun i =>
    (IGBlueprint.Lib.N5_4.fieldGraph_graphPath hq (wr i).1).1
  have mY : ∀ i, AEMeasurable (Y i) ν := by
    intro i
    by_cases k : Q i
    · have e : Y i = fun B => graphPath p.q (w i) (Gf (Dc i) B) := funext fun B => if_pos k
      rw [e]
      exact (mgraph i).comp_aemeasurable (hGf (Dc i) ⟨Dmem i, k⟩).2.1.1
    · have e : Y i = fun B => IGBlueprint.Lib.N14_4.mapOnTrace L g0 (B.after (B.through {D0.enter})) :=
        funext fun B => if_neg k
      rw [e]; exact mT0.comp_aemeasurable mafter
  set X : (fun D : Chamber => D.U) '' I.disks A s → Curve → Curve := fun i => (mY i).mk (Y i) with hX
  have XY : ∀ i, Y i =ᵐ[ν] X i := fun i => (mY i).ae_eq_mk
  -- the interior pieces
  have inner : ∀ i, Q i → ∀ᵐ B ∂ν, X i B = ((Dc i).piece B).map (InverseOn (Dc i).chart (closure half)) := by
    intro i k
    filter_upwards [XY i, (hGf (Dc i) ⟨Dmem i, k⟩).2.2] with B hB h2
    rw [← hB, h2]
    simp only [hY, hw, if_pos k]
  have lastp : ∀ i, ¬ Q i → ∀ᵐ B ∂ν, X i B = (B.after (B.through {D0.enter})).map g0 := by
    intro i k
    filter_upwards [XY i, afterL] with B hB h2
    rw [← hB]
    simp only [hY, if_neg k]
    exact IGBlueprint.Lib.N14_4.mapOnTrace_apply h2
  have intinj : ∀ a b, Dc a = Dc b → a = b := fun a b k =>
    Subtype.ext ((DU a).symm.trans ((congrArg (fun D : Chamber => D.U) k).trans (DU b)))
  have indep : iIndepFun X ν := by
    set past : Curve → Curve := fun B => B.through {D0.enter} with hpast
    set after : Curve → Curve := fun B => B.after (B.through {D0.enter}) with hafter
    set H : (fun D : Chamber => D.U) '' I.disks A s → Curve → Curve := fun i c =>
      IGBlueprint.Lib.N14_4.mapOnTrace (closure (Dc i).U) (InverseOn (Dc i).chart K)
        (c.between (Dc i).enter (Dc i).leave) with hH
    have mB : ∀ x y : Sph, Measurable (fun c : Curve => c.between x y) := by
      intro x y
      have m1 : Measurable (fun c : Curve => c.firstTime {x}) :=
        IGBlueprint.Lib.N2_9.measurable_firstTime isClosed_singleton
      have m2 : Measurable (fun c : Curve => c.firstTime {y}) :=
        IGBlueprint.Lib.N2_9.measurable_firstTime isClosed_singleton
      exact IGBlueprint.Lib.CurveMeas.measurable_part.comp (measurable_id.prodMk (m1.prodMk m2))
    have mH : ∀ i, Measurable (H i) := by
      intro i
      have h : StripChart (Dc i).chart (Dc i).U (Dc i).enter (Dc i).leave :=
        Classical.epsilon_spec (Dmem i).2.1
      have hL' : (Dc i).chart '' K = closure (Dc i).U := chart_image (Dmem i).2.1
      have cp : IsCompact (closure (Dc i).U) := hL' ▸ hKc.image_of_continuousOn h.1.1.2
      have co : ContinuousOn (InverseOn (Dc i).chart K) (closure (Dc i).U) :=
        hL' ▸ IGBlueprint.Lib.N14_1.continuousOn_inverseOn hKc h.1.1.2 h.2
      exact (IGBlueprint.Lib.N14_4.measurable_mapOnTrace cp co).comp (mB (Dc i).enter (Dc i).leave)
    have intH : ∀ i, Q i → X i =ᵐ[ν] H i ∘ past := by
      intro i k
      filter_upwards [inner i k, hord] with B h1 ho
      have b := G.before B ho (Dc i) (Dmem i) k D0 hD0 e0
      have tr : ((Dc i).piece (B.through {D0.enter})).trace ⊆ closure (Dc i).U := by
        rw [b.1]; exact b.2
      rw [h1, ← b.1]
      exact (IGBlueprint.Lib.N14_4.mapOnTrace_apply tr).symm
    have ipa : ∀ a b : Set Curve, MeasurableSet a → MeasurableSet b →
        ν (past ⁻¹' a ∩ after ⁻¹' b) = ν (past ⁻¹' a) * ν (after ⁻¹' b) := by
      intro a b ha hb
      have e1 : ν (after ⁻¹' b) = F b := by
        rw [← lawafter, Measure.map_apply_of_aemeasurable mafter hb]
      rw [e1, mul_comm]
      exact hrect a b ha hb
    have hI : iIndepFun (fun i : {i // Q i} => X i.1) ν := by
      set j : {i // Q i} → {D ∈ I.disks A s | Disjoint (closure D.U) I.oneEdge} :=
        fun i => ⟨Dc i.1, Dmem i.1, i.2⟩ with hj
      have ji : Function.Injective j := fun a b k =>
        Subtype.ext (intinj _ _ (congrArg Subtype.val k))
      have h1 := (hind.precomp ji).comp (fun i => graphPath p.q (w i.1) ∘ Prod.snd)
        (fun i => (mgraph i.1).comp measurable_snd)
      refine h1.congr fun i => ?_
      refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun B => ?_) (XY i.1)
      exact (if_pos i.2).symm
    set i0 : (fun D : Chamber => D.U) '' I.disks A s := ⟨D0.U, D0, hD0, rfl⟩ with hi0
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro T sets hs
    have hint := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hI
    have onlyint : ∀ T : Finset ((fun D : Chamber => D.U) '' I.disks A s), (∀ i ∈ T, Q i) →
        (∀ i ∈ T, MeasurableSet (sets i)) → ν (⋂ i ∈ T, X i ⁻¹' sets i) = ∏ i ∈ T, ν (X i ⁻¹' sets i) := by
      intro T hT hm
      have h2 := hint (T.subtype Q) (sets := fun i => sets i.1) (fun i hi => hm i.1 (Finset.mem_subtype.1 hi))
      have e1 : (⋂ i ∈ T.subtype Q, X i.1 ⁻¹' sets i.1) = ⋂ i ∈ T, X i ⁻¹' sets i := by
        ext B
        simp only [mem_iInter, Finset.mem_subtype]
        exact ⟨fun h i hi => h ⟨i, hT i hi⟩ hi, fun h i hi => h i.1 hi⟩
      have e2 : ∏ i ∈ T.subtype Q, ν (X i.1 ⁻¹' sets i.1) = ∏ i ∈ T, ν (X i ⁻¹' sets i) := by
        rw [Finset.prod_subtype_eq_prod_filter (fun i => ν (X i ⁻¹' sets i)), Finset.filter_true_of_mem hT]
      rw [e1, e2] at h2
      exact h2
    have other : ∀ i, i ≠ i0 → Q i := by
      intro i ne
      by_contra k
      exact ne (Subtype.ext ((DU i).symm.trans (congrArg (fun D : Chamber => D.U) (term i k))))
    by_cases h0 : i0 ∈ T
    · have rest : ∀ i ∈ T.erase i0, Q i := fun i hi => other i (Finset.mem_erase.1 hi).1
      have k0 : ¬ Q i0 := by
        have e : Dc i0 = D0 := by simp only [hDc, hi0, if_pos]
        simp only [hQ, e]
        exact not_disjoint_iff_nonempty_inter.2 e0
      rw [← Finset.insert_erase h0, Finset.prod_insert (Finset.notMem_erase _ _), Finset.set_biInter_insert,
        ← onlyint (T.erase i0) rest (fun i hi => hs i (Finset.mem_of_mem_erase hi))]
      have a1 : (X i0 ⁻¹' sets i0 : Set Curve) =ᵐ[ν]
          (after ⁻¹' (IGBlueprint.Lib.N14_4.mapOnTrace L g0 ⁻¹' sets i0) : Set Curve) := by
        have : X i0 =ᵐ[ν] IGBlueprint.Lib.N14_4.mapOnTrace L g0 ∘ after := by
          refine (XY i0).symm.trans (Filter.Eventually.of_forall fun B => ?_)
          exact if_neg k0
        refine this.mono fun B hB => ?_
        change (X i0 B ∈ sets i0) = (IGBlueprint.Lib.N14_4.mapOnTrace L g0 (after B) ∈ sets i0)
        rw [hB]; rfl
      have a2 : (⋂ i ∈ T.erase i0, X i ⁻¹' sets i : Set Curve) =ᵐ[ν]
          (past ⁻¹' (⋂ i ∈ T.erase i0, H i ⁻¹' sets i) : Set Curve) := by
        have := (Filter.eventually_all_finset (T.erase i0)).2 (fun i hi => intH i (rest i hi))
        refine this.mono fun B hB => ?_
        change (B ∈ ⋂ i ∈ T.erase i0, X i ⁻¹' sets i) = (past B ∈ ⋂ i ∈ T.erase i0, H i ⁻¹' sets i)
        apply propext
        simp only [mem_iInter, mem_preimage]
        exact forall₂_congr fun i hi => by rw [hB i hi]; rfl
      rw [measure_congr (a1.inter a2), measure_congr a1, measure_congr a2, inter_comm,
        ipa _ _ (Finset.measurableSet_biInter _ fun i hi => mH i (hs i (Finset.mem_of_mem_erase hi)))
          (mT0 (hs i0 h0)), mul_comm]
    · exact onlyint T (fun i hi => other i fun e => h0 (e ▸ hi)) hs
  refine ⟨_, hcount, Dc, w, X, Dmem, fun E hE => ⟨⟨E.U, E, hE, rfl⟩, DU _⟩,
    fun a b hab k => hab (Subtype.ext ((DU a).symm.trans (k.trans (DU b)))), wr, fun i => ?_,
    fun i => (mY i).measurable_mk, indep, fun i => ?_, fun i => ?_⟩
  · by_cases k : Q i
    · exact Or.inl ⟨k, by simp only [hw, if_pos k]⟩
    · refine Or.inr ⟨not_disjoint_iff_nonempty_inter.1 k, ?_⟩
      have e : w i = w0 := by simp only [hw, if_neg k]
      rw [e, term i k]; exact hw0
  · by_cases k : Q i
    · have hG := (hGf (Dc i) ⟨Dmem i, k⟩).2.1
      have e : X i =ᵐ[ν] graphPath p.q (w i) ∘ Gf (Dc i) := by
        refine (XY i).symm.trans (Filter.Eventually.of_forall fun B => ?_)
        exact if_pos k
      have gl := IGBlueprint.Lib.N5_4.hasLawOn_graphPath hq (wr i).1
      have eS : cellStop I (Dc i) = ∅ := by
        unfold cellStop
        have : closure (Dc i).U ∩ I.oneEdge = ∅ := disjoint_iff_inter_eq_empty.1 k
        rw [this, image_empty]
      have et : (fun x : Curve × HField => x.1.through (cellStop I (Dc i))) = Prod.fst := by
        funext x
        rw [eS]
        unfold Curve.through
        have : x.1.firstTime ∅ = 1 := by simp [Curve.firstTime]
        rw [this, IGBlueprint.Lib.N1_1.part_zero_one]
      have gp : (ν.map (Gf (Dc i))) = (w i).field p.q := by
        have e : w i = I.word p s A (Dc i) := by simp only [hw, if_pos k]
        rw [e]; exact hG.2
      rw [Measure.map_congr e, et, IGBlueprint.Lib.N15_6.paired_fst hq (wr i).1,
        ← AEMeasurable.map_map_of_aemeasurable (mgraph i).aemeasurable hG.1, gp]
      exact gl.2
    · have e0' : w i = w0 := by simp only [hw, if_neg k]
      have e : X i =ᵐ[ν] IGBlueprint.Lib.N14_4.mapOnTrace L g0 ∘ fun B => B.after (B.through {D0.enter}) := by
        refine (XY i).symm.trans (Filter.Eventually.of_forall fun B => ?_)
        exact if_neg k
      have et : (fun x : Curve × HField => x.1.through (cellStop I (Dc i)))
          = (fun c : Curve => c.through (cellStop I D0)) ∘ Prod.fst := by
        rw [term i k]; rfl
      rw [Measure.map_congr e, ← AEMeasurable.map_map_of_aemeasurable mT0.aemeasurable mafter, lawafter, hF2,
        Measure.map_map mT0 (show Measurable (fun c : Curve => (IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V) from mthV.comp mT1), e0', et,
        ← Measure.map_map mthS measurable_fst, IGBlueprint.Lib.N15_6.paired_fst hq w0o]
      refine Measure.map_congr ?_
      filter_upwards [hch] with c hc
      have tl := trL c hc
      have tv : ((IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V).trace ⊆ L := (thsub _ _).trans tl
      show IGBlueprint.Lib.N14_4.mapOnTrace L g0 ((IGBlueprint.Lib.N14_4.mapOnTrace K f0 c).through V)
        = c.through (cellStop I D0)
      rw [IGBlueprint.Lib.N14_4.mapOnTrace_apply tv]
      rw [IGBlueprint.Lib.N14_4.mapOnTrace_apply hc] at tv tl ⊢
      have inv : (c.map f0).map g0 = c := by
        have := (IGBlueprint.Lib.N14_4.mapOnTrace_inverse h0).1 c hc
        rwa [IGBlueprint.Lib.N14_4.mapOnTrace_apply hc, IGBlueprint.Lib.N14_4.mapOnTrace_apply tl] at this
      have right : ∀ y ∈ L, f0 (g0 y) = y := fun y hy => (Classical.epsilon_spec (p := fun x => x ∈ K ∧ f0 x = y) hy).2
      have hm : ∀ x ∈ L, x ∈ V ↔ g0 x ∈ cellStop I D0 := by
        intro x hx
        rw [hstop, ← hVL]
        refine ⟨mem_image_of_mem g0, ?_⟩
        rintro ⟨y, hy, e⟩
        have : y = x := by rw [← right y hy.1, e, right x hx]
        exact this ▸ hy
      have gc : ContinuousOn g0 L := IGBlueprint.Lib.N14_1.continuousOn_inverseOn hKc h0.1.1.2 h0.2
      have := IGBlueprint.E3.ThroughMap.through_map (F := g0) (c := c.map f0) (V := V)
        (V' := cellStop I D0) (E := L) (K := L) gc tl Vc Sc hm tv
      rw [← this, inv]
  · by_cases k : Q i
    · refine (inner i k).mono fun B hB => ?_
      unfold cellPiece
      rw [if_pos k]; exact hB
    · refine (lastp i k).mono fun B hB => ?_
      have nk : ¬ Disjoint (closure (Dc i).U) I.oneEdge := k
      unfold cellPiece
      rw [if_neg nk, term i k]; exact hB

/-- F, from F0, F1, F2: the words of `chambers_exist`. -/
theorem chambers_exist_of (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∃ (C : Cells p.q (heldDomain (z.1.outer, z.1, z.2.1)) (fun B => pairDomain (z.1, pairAt j z.2.2 B))
          (κ (z.1, z.2.2))) (ch : C.ι → Chamber), Canon z.1 p z.2.2 (!j) C ch := by
  have hflow := ae_of_ae_map (μ := ρ) (f := fun z : Seen => (z.1, z.2.2))
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).aemeasurable hML.2.2.2.2
  filter_upwards [hflow, held_facts p P hp hP u hu δ hm ht J hJ e S D hae j ρ κ hML] with z hz hz0 hpos
  obtain ⟨hI, hs, htr⟩ := hz0 hpos
  have := hML.2.1 (z.1, z.2.2)
  have hfl := hz hpos
  obtain ⟨B0, hB0⟩ : (Tests z.1 z.2.2 (!j)).Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  have G := chamber_geometry z.1 hI hs z.2.2 (!j) ⟨B0, hB0.2⟩
  have hord : ∀ᵐ B ∂κ (z.1, z.2.2), z.1.ordered (if !j then (z.2.2, B) else (B, z.2.2)) := by
    obtain ⟨-, -, -, h⟩ := hfl
    exact h
  obtain ⟨ι, hι, Dc, w, X, hD, hsurj, hne, hr, hw, hX, hind, hlaw, hXeq⟩ :=
    chamber_laws z.1 p hp z.2.2 (!j) G (κ (z.1, z.2.2)) hfl
  have hV : heldDomain (z.1.outer, z.1, z.2.1) = pt ⁻¹' (z.1.region \ inRegion z.1 z.2.2) := by
    exact congrArg (fun T => pt ⁻¹' T) htr
  have hW : ∀ B, pairDomain (z.1, pairAt j z.2.2 B) =
      pt ⁻¹' (z.1.region \ inRegion z.1 z.2.2) \ pt ⁻¹' inRegion z.1 B := by
    intro B
    unfold pairDomain pairAt
    cases j
    · show pt ⁻¹' (z.1.region \ (inRegion z.1 z.2.2 ∪ inRegion z.1 B)) = _
      rw [← diff_diff, preimage_diff]
    · show pt ⁻¹' (z.1.region \ (inRegion z.1 B ∪ inRegion z.1 z.2.2)) = _
      rw [union_comm, ← diff_diff, preimage_diff]
  have hU : (⋃ i, cellDomain z.1 (Dc i)) = ⋃ E ∈ z.1.disks z.2.2 (!j), cellDomain z.1 E := by
    refine Subset.antisymm (iUnion_subset fun i => subset_biUnion_of_mem (u := cellDomain z.1) (hD i))
      (iUnion₂_subset fun E hE => ?_)
    obtain ⟨i, hi⟩ := hsurj E hE
    have : cellDomain z.1 (Dc i) = cellDomain z.1 E := by unfold cellDomain; rw [hi]
    exact this ▸ subset_iUnion (fun i => cellDomain z.1 (Dc i)) i
  choose f hf hg hgf hfg using fun i => G.chart (Dc i) (hD i)
  have hmoved : ∀ᵐ B ∂κ (z.1, z.2.2), pairDomain (z.1, pairAt j z.2.2 B) =
      (heldDomain (z.1.outer, z.1, z.2.1) \ ⋃ i, cellDomain z.1 (Dc i)) ∪
        ⋃ i, cellDomain z.1 (Dc i) \ cellCoord z.1 (Dc i) ⁻¹' (pt ⁻¹' (X i B).trace) := by
    filter_upwards [hord, ae_all_iff.2 hXeq] with B hB hXB
    have hpiece : ∀ i x, x ∈ cellDomain z.1 (Dc i) →
        (x ∈ pt ⁻¹' inRegion z.1 B ↔ cellCoord z.1 (Dc i) x ∈ pt ⁻¹' (X i B).trace) := by
      intro i x hx
      have := Set.ext_iff.1 (G.piece B hB (Dc i) (hD i)) x
      rw [hXB i]
      exact ⟨fun h => (this.1 ⟨h, hx⟩).2, fun h => (this.2 ⟨hx, h⟩).1⟩
    rw [hW, hV]
    ext x
    constructor
    · rintro ⟨hxV, hxB⟩
      by_cases hx : x ∈ ⋃ i, cellDomain z.1 (Dc i)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact Or.inr (mem_iUnion.2 ⟨i, hi, fun h => hxB ((hpiece i x hi).2 h)⟩)
      · exact Or.inl ⟨hxV, hx⟩
    · rintro (⟨hxV, hx⟩ | hx)
      · exact ⟨hxV, fun h => hx (hU ▸ G.cover B hB ⟨h, hxV⟩)⟩
      · obtain ⟨i, hi, hn⟩ := mem_iUnion.1 hx
        exact ⟨G.sub (Dc i) (hD i) hi, fun h => hn ((hpiece i x hi).1 h)⟩
  refine ⟨{ ι := ι, countable := hι, w := w, ready := hr, S := fun i => cellStop z.1 (Dc i),
            closed := fun i => G.closed _ (hD i), U := fun i => cellDomain z.1 (Dc i),
            isOpen := fun i => G.isOpen _ (hD i),
            disj := fun a b hab => G.disj _ (hD a) _ (hD b) (hne hab),
            sub := fun i => hV ▸ G.sub _ (hD i), rest := by rw [hU, hV]; exact G.rest,
            f := f, g := fun i => cellCoord z.1 (Dc i), hf := hf, hg := hg, gf := hgf, fg := hfg,
            X := X, meas := hX, indep := hind, law := hlaw, moved := hmoved }, Dc, fun i => ?_⟩
  exact ⟨hD i, rfl, rfl, rfl, hw i, hXeq i⟩

#print axioms IGBlueprint.E3.chamber_laws
#print axioms IGBlueprint.E3.chamber_geometry_of
#print axioms IGBlueprint.E3.gap_facts
#print axioms IGBlueprint.E3.held_facts
#print axioms IGBlueprint.E3.region_trace
#print axioms IGBlueprint.E3.trace_cross
#print axioms IGBlueprint.E3.ae_map_of_ae_image
#print axioms IGBlueprint.E3.chambers_exist_of

end IGBlueprint.E3
#print axioms IGBlueprint.E3.pieces_off
#print axioms IGBlueprint.E3.pocket_facts
#print axioms IGBlueprint.Piece.through
