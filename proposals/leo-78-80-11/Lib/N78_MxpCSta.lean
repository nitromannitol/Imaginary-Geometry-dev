import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N78_2Passes
import IGBlueprint.Lib.N78_2Copies
import IGBlueprint.Lib.N78_MpqTop
import IGBlueprint.Lib.N78_MpqBef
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
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinCell
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N77_4StubLift
import IGBlueprint.Lib.N80_4MapAnalytic

/-!
# Node 78.1, `chambers_exist`: two tools on curves

Taken over from the other group, `proposals/w1-decorlaw-root/DL78/PiecesChambers.lean`, commit 949428d3, proofs unchanged, under another name space.
`Stays`: a simple path which avoids the unbounded walls of a disk and ends in the closed disk stays in it. `ThroughMap`: a chart respects `through`.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped Real Topology
open Filter

section StaysSection
noncomputable section

/-! A simple path which avoids the unbounded walls of a disk and ends in the closed disk stays in it. -/
namespace IGBlueprint.Lib.N78_MxpB.Stays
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

end IGBlueprint.Lib.N78_MxpB.Stays


end
end StaysSection


namespace IGBlueprint.Lib.N78_MxpB.ThroughMap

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

end IGBlueprint.Lib.N78_MxpB.ThroughMap

