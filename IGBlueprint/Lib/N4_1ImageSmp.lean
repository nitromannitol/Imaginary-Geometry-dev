import IGBlueprint.Lib.N4_1ImageSide
import IGBlueprint.Lib.N4_1ImageSetup

/-!
# Node 4.1, the law of the image: one sample

`Smp` collects what one sample provides: the chart between the two stages, the path of the word
of `A` with its Brownian motion, and the seed images of `0` without singular part. On the image
side the seed images have no singular part either (`Smp.dfBR`, `Smp.dfBL`), the marks of the two
words correspond on both sides of the driver (`Smp.side_right`, `Smp.side_left`), and the
threshold conditions agree at corresponding times up to the end (`Smp.thr_iff`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- One sample. -/
structure Smp (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ) (a b : Stage) (S : ℝ≥0)
    (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ) (β : ℝ≥0 → ℝ) : Prop where
  two : Two N A B l r K a b S s f
  hq : 0 < q
  hAB : A.matchesOn N q B
  path : IsIntegratedSLEPath q A.word.xL A.word.xR A.word.ρL A.word.ρR a.W (a.toDrive.left A.word)
    (a.toDrive.right A.word) β a.life
  dfR : ∀ u ≤ S, forceDefect (fun t : ℝ≥0 => a.toDrive.realDriver t)
    (fun t : ℝ≥0 => rightImg a.toDrive.realDriver 0 t) u = 0
  dfL : ∀ u ≤ S, forceDefect (fun t : ℝ≥0 => -a.toDrive.realDriver t)
    (fun t : ℝ≥0 => rightImg (fun s => -a.toDrive.realDriver s) 0 t) u = 0

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ} {β : ℝ≥0 → ℝ}

variable (H : Smp q N A B l r K a b S s f β)
include H

theorem Smp.real : RChart S K (bigM K (B.wall l)) a.toDrive.realDriver b.toDrive.realDriver
    (clockAt s S) (endAt a S (A.wall l)) (endAt a S (A.wall r)) (gR f) (dR f) (hR f) (jR f)
    (vR a f) := H.two.setup.real

theorem Smp.wan : Continuous fun s => -a.toDrive.realDriver s := H.two.wa.neg
theorem Smp.wbn : Continuous fun s => -b.toDrive.realDriver s := H.two.wb.neg

omit H in
theorem coe_mem {t : ℝ≥0} (ht : t ≤ S) : (t : ℝ) ∈ Icc (0 : ℝ) S := ⟨t.coe_nonneg, ht⟩

omit H in
theorem clock_coe {t : ℝ≥0} (ht : t ≤ S) : clockAt s S t = s t := by
  rw [clockAt_eq (coe_mem ht), Real.toNNReal_coe]

theorem Smp.clock_mono {t : ℝ≥0} (ht : t ≤ S) : s t ≤ s S :=
  H.two.chart.mono.monotoneOn ht (mem_Iic.2 le_rfl) ht

/-! ### The ends -/

theorem Smp.up_eq {t : ℝ≥0} (ht : t ≤ S) :
    endAt a S (A.wall r) t = rightImg a.toDrive.realDriver (A.wall r) t := by
  obtain ⟨h1, h2⟩ := N4_1Gap.right_flow H.two.wa H.two.wa0 t.coe_nonneg H.two.setup.Ar
    (H.two.ends_exposed ht).2
  rw [endAt_eq (coe_mem ht), rightImg_eq_gImg H.two.wa t.coe_nonneg h1, h2, Real.toNNReal_coe,
    N4_1Gap.flow_re, N4_1Gap.realDriver_coe]

theorem Smp.lo_eq {t : ℝ≥0} (ht : t ≤ S) :
    endAt a S (A.wall l) t = limg a.toDrive.realDriver (A.wall l) t := by
  obtain ⟨h1, h2⟩ := N4_1Gap.left_flow H.two.wa H.two.wa0 t.coe_nonneg H.two.setup.Al
    (H.two.ends_exposed ht).1
  rw [endAt_eq (coe_mem ht), limg, rightImg_eq_gImg H.wan t.coe_nonneg h1, h2,
    Real.toNNReal_coe, N4_1Gap.flow_re, N4_1Gap.realDriver_coe, neg_neg]

theorem Smp.exposed_b {x : ℝ} (hx : x = l ∨ x = r) {u : ℝ≥0} (hu : u ≤ s S) :
    b.toDrive.exposed (B.wall x) u := (H.two.chart.ends x hx).2.1.imp fun _ hv =>
  QuantumZipper.isForwardSol_restrict hv u.coe_nonneg (NNReal.coe_le_coe.2 hu)

/-- Marks beyond the ends stay away from the image driver. -/
theorem Smp.farB_right {u : ℝ≥0} (hu : u ≤ s S) {p : ℝ} (hp : B.wall r ≤ p) :
    K⁻¹ * K⁻¹ ≤ rightImg b.toDrive.realDriver p u - b.toDrive.realDriver u := by
  obtain ⟨h1, h2⟩ := N4_1Gap.right_flow H.two.wb H.two.wb0 u.coe_nonneg H.two.setup.Br
    (H.exposed_b (Or.inr rfl) hu)
  have h3 := (H.two.setup.image_gap (u := u) ⟨u.coe_nonneg, hu⟩).2
  rw [Real.toNNReal_coe] at h3
  have h4 : rightImg b.toDrive.realDriver (B.wall r) u = (flow b u (B.wall r)).re := by
    rw [rightImg_eq_gImg H.two.wb u.coe_nonneg h1, h2, N4_1Gap.flow_re, N4_1Gap.realDriver_coe]
  have h5 := rightImg_mono_index H.two.wb u.coe_nonneg hp
  linarith

theorem Smp.farB_left {u : ℝ≥0} (hu : u ≤ s S) {p : ℝ} (hp : p ≤ B.wall l) :
    K⁻¹ * K⁻¹ ≤ b.toDrive.realDriver u - limg b.toDrive.realDriver p u := by
  obtain ⟨h1, h2⟩ := N4_1Gap.left_flow H.two.wb H.two.wb0 u.coe_nonneg H.two.setup.Bl
    (H.exposed_b (Or.inl rfl) hu)
  have h3 := (H.two.setup.image_gap (u := u) ⟨u.coe_nonneg, hu⟩).1
  rw [Real.toNNReal_coe] at h3
  have h4 : limg b.toDrive.realDriver (B.wall l) u = (flow b u (B.wall l)).re := by
    rw [limg, rightImg_eq_gImg H.wbn u.coe_nonneg h1, h2, N4_1Gap.flow_re,
      N4_1Gap.realDriver_coe, neg_neg]
  have h5 := rightImg_mono_index H.wbn u.coe_nonneg (neg_le_neg hp)
  unfold limg at h4 ⊢
  linarith

/-! ### Solutions on the side of `A` -/

theorem Smp.solR {p : ℝ} (hp : 0 ≤ p) :
    FSol a.toDrive.realDriver S p (rightImg a.toDrive.realDriver p) :=
  fsol_right H.two.wa H.two.wa0 hp H.dfR

theorem Smp.solL {p : ℝ} (hp : p ≤ 0) :
    FSol a.toDrive.realDriver S p (limg a.toDrive.realDriver p) :=
  fsol_left H.two.wa H.two.wa0 hp H.dfL

theorem Smp.gap_right {t : ℝ≥0} (ht : t ≤ S) : K⁻¹ ≤
    rightImg a.toDrive.realDriver (A.wall r) t - a.toDrive.realDriver t := by
  rw [← H.up_eq ht]; exact H.real.gU t (coe_mem ht)

theorem Smp.gap_left {t : ℝ≥0} (ht : t ≤ S) : K⁻¹ ≤
    a.toDrive.realDriver t - limg a.toDrive.realDriver (A.wall l) t := by
  rw [← H.lo_eq ht]; exact H.real.gL t (coe_mem ht)

theorem Smp.K_pos : 0 < K := by linarith [H.real.one]

/-- A right mark near the driver stays strictly between the two ends. -/
theorem Smp.inside_right {p : ℝ} (hp : 0 ≤ p) (hpr : p < A.wall r) {t : ℝ≥0} (ht : t ≤ S) :
    rightImg a.toDrive.realDriver p t ∈
      Ioo (endAt a S (A.wall l) t) (endAt a S (A.wall r) t) := by
  have hKi : 0 < K⁻¹ := inv_pos.2 H.K_pos
  have h1 := le_rightImg H.two.wa p t.coe_nonneg
  have h2 := H.real.gL t (coe_mem ht)
  refine ⟨by linarith, ?_⟩
  have hg : ∀ u ∈ Icc (0 : ℝ) S, K⁻¹ ≤
      |rightImg a.toDrive.realDriver (A.wall r) u - a.toDrive.realDriver u| := fun u hu => by
    have h3 := H.gap_right (t := u.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [Real.coe_toNNReal _ hu.1] at h3
    exact h3.trans (le_abs_self _)
  obtain ⟨E, hE, he⟩ := FSol.order H.two.wa S.coe_nonneg (H.solR hp) (H.solR H.two.setup.Ar.le) hKi
    hg t (coe_mem ht)
  rw [H.up_eq ht]
  have := mul_pos (sub_pos.2 hpr) hE
  linarith

theorem Smp.inside_left {p : ℝ} (hp : p ≤ 0) (hpl : A.wall l < p) {t : ℝ≥0} (ht : t ≤ S) :
    limg a.toDrive.realDriver p t ∈
      Ioo (endAt a S (A.wall l) t) (endAt a S (A.wall r) t) := by
  have hKi : 0 < K⁻¹ := inv_pos.2 H.K_pos
  have h1 : -a.toDrive.realDriver t ≤ _ := le_rightImg H.wan (-p) t.coe_nonneg
  have h2 := H.real.gU t (coe_mem ht)
  refine ⟨?_, by unfold limg; linarith⟩
  have hg : ∀ u ∈ Icc (0 : ℝ) S, K⁻¹ ≤
      |limg a.toDrive.realDriver (A.wall l) u - a.toDrive.realDriver u| := fun u hu => by
    have h3 := H.gap_left (t := u.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hu.2)
    rw [Real.coe_toNNReal _ hu.1] at h3
    rw [abs_sub_comm]
    exact h3.trans (le_abs_self _)
  obtain ⟨E, hE, he⟩ := FSol.order H.two.wa S.coe_nonneg (H.solL hp) (H.solL H.two.setup.Al.le) hKi
    hg t (coe_mem ht)
  rw [H.lo_eq ht]
  have := mul_pos (sub_pos.2 hpl) hE
  linarith

/-! ### The images correspond -/

theorem Smp.corr_right {x : ℝ} (hx : x ∈ Ico 0 r) {t : ℝ≥0} (ht : t ≤ S) :
    gR f t (rightImg a.toDrive.realDriver (A.wall x) t) =
      rightImg b.toDrive.realDriver (B.wall x) (s t) := by
  have h := (H.two.right_corr ht hx).2
  rwa [gR, Real.toNNReal_coe]

theorem Smp.corr_left {x : ℝ} (hx : x ∈ Ioc l 0) {t : ℝ≥0} (ht : t ≤ S) :
    gR f t (limg a.toDrive.realDriver (A.wall x) t) = limg b.toDrive.realDriver (B.wall x) (s t) := by
  have h := (H.two.left_corr ht hx).2
  rwa [gR, Real.toNNReal_coe]

theorem Smp.origin : gR f 0 0 = 0 := by
  have h := H.corr_right (x := 0) ⟨le_rfl, H.two.zero_mem.2⟩ (t := 0) bot_le
  rw [wall_origin H.two.hA, wall_origin H.two.hB, H.two.chart.zero, NNReal.coe_zero,
    rightImg_zero H.two.wa H.two.wa0 le_rfl, rightImg_zero H.two.wb H.two.wb0 le_rfl] at h
  exact h

/-- The seed images of the image driver have no singular part. -/
theorem Smp.dfBR : ∀ u ≤ s S, forceDefect (fun t : ℝ≥0 => b.toDrive.realDriver t)
    (fun t : ℝ≥0 => rightImg b.toDrive.realDriver 0 t) u = 0 := by
  have h := H.real.force (V := rightImg b.toDrive.realDriver 0) (H.solR le_rfl) (fun t ht => ?_)
    fun t ht => ?_
  · rw [H.origin, clock_last] at h
    exact fun u hu => h.defect (NNReal.coe_nonneg _) hu
  · have ht' : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
    have := H.inside_right le_rfl H.two.setup.Ar ht'
    rwa [Real.coe_toNNReal _ ht.1] at this
  · have ht' : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
    have h := H.corr_right (x := 0) ⟨le_rfl, H.two.zero_mem.2⟩ ht'
    rw [wall_origin H.two.hA, wall_origin H.two.hB, ← clock_coe ht', Real.coe_toNNReal _ ht.1] at h
    exact h.symm

theorem Smp.dfBL : ∀ u ≤ s S, forceDefect (fun t : ℝ≥0 => -b.toDrive.realDriver t)
    (fun t : ℝ≥0 => rightImg (fun s => -b.toDrive.realDriver s) 0 t) u = 0 := by
  have h := H.real.force (V := limg b.toDrive.realDriver 0) (H.solL le_rfl) (fun t ht => ?_)
    fun t ht => ?_
  · rw [H.origin, clock_last] at h
    have h' : FSol (fun s => -b.toDrive.realDriver s) (s S) 0
        (rightImg (fun s => -b.toDrive.realDriver s) 0) := by
      have e : ∀ u, 2 / (rightImg (fun s => -b.toDrive.realDriver s) 0 u - -b.toDrive.realDriver u) =
          -(2 / (limg b.toDrive.realDriver 0 u - b.toDrive.realDriver u)) := fun u => by
        rw [limg, neg_zero, show rightImg (fun s => -b.toDrive.realDriver s) 0 u -
          -b.toDrive.realDriver u = -(-rightImg (fun s => -b.toDrive.realDriver s) 0 u -
            b.toDrive.realDriver u) by ring, div_neg]
      refine ⟨?_, ?_, fun t ht => ?_, ?_⟩
      · refine h.cont.neg.congr fun t _ => ?_
        show _ = -limg b.toDrive.realDriver 0 t
        rw [limg, neg_zero, neg_neg]
      · simp only [e]; exact h.int.neg
      · simp only [e, intervalIntegral.integral_neg]
        have := h.eq t ht
        rw [limg, neg_zero] at this
        linarith
      · filter_upwards [h.ne] with t ht ht' he
        exact ht ht' (by rw [limg, neg_zero, ← he, neg_neg])
    exact fun u hu => h'.defect (NNReal.coe_nonneg _) hu
  · have ht' : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
    have := H.inside_left le_rfl H.two.setup.Al ht'
    rwa [Real.coe_toNNReal _ ht.1] at this
  · have ht' : t.toNNReal ≤ S := Real.toNNReal_le_iff_le_coe.2 ht.2
    have h := H.corr_left (x := 0) ⟨H.two.zero_mem.1, le_rfl⟩ ht'
    rw [wall_origin H.two.hA, wall_origin H.two.hB, ← clock_coe ht', Real.coe_toNNReal _ ht.1] at h
    exact h.symm

theorem Smp.solBR {p : ℝ} (hp : 0 ≤ p) :
    FSol b.toDrive.realDriver (s S) p (rightImg b.toDrive.realDriver p) :=
  fsol_right H.two.wb H.two.wb0 hp H.dfBR

theorem Smp.solBL {p : ℝ} (hp : p ≤ 0) :
    FSol b.toDrive.realDriver (s S) p (limg b.toDrive.realDriver p) :=
  fsol_left H.two.wb H.two.wb0 hp H.dfBL

/-! ### The two sides at one time -/

theorem Smp.loc {t : ℝ≥0} (ht : t ≤ S) : LocAt K (endAt a S (A.wall l) t) (endAt a S (A.wall r) t)
    (a.toDrive.realDriver t) (b.toDrive.realDriver (s t)) (gR f t) (dR f t) (hR f t) := by
  have R := H.real
  have ht' := coe_mem ht
  have hKi : 0 < K⁻¹ := inv_pos.2 H.K_pos
  refine ⟨R.one, ⟨by linarith [R.gL t ht'], by linarith [R.gU t ht']⟩, fun x hx => R.jet.dx t ht' x hx,
    fun x hx => R.jet.dxx t ht' x hx, fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := R.bd t ht' x (Ioo_subset_Icc_self hx)
    exact ⟨h1, h2, h3⟩
  · exact (R.slope t ht' x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy) hxy).1
  · rw [R.drv t ht', clock_coe ht]

theorem Smp.side_right {t : ℝ≥0} (ht : t ≤ S) :
    SideAt K (endAt a S (A.wall l) t) (endAt a S (A.wall r) t) (a.toDrive.realDriver t)
      (b.toDrive.realDriver (s t)) (gR f t) A.word.right B.word.right (near A l r) (near B l r)
      (carry A B l r) (fun p => rightImg a.toDrive.realDriver p t)
      (fun p => rightImg b.toDrive.realDriver p (s t)) := by
  have h2 := H.two
  have hordA := h2.hA.1.1
  have hordB := h2.hB.1.1
  refine ⟨fun p hp hn => ?_, fun p hp hn => ?_, fun p hp hn => ?_,
    fun φ => mass_right H.hq h2.hN h2.hA h2.hB H.hAB h2.out φ⟩
  · obtain ⟨i, hi⟩ := mem_right hp
    have hp0 : 0 ≤ p.1 := hi ▸ hordA.2.2.2 i
    refine ⟨H.inside_right hp0 hn.2 ht, ?_⟩
    obtain ⟨x, hx, he⟩ := exists_wall h2.hN h2.hA h2.out hn
    have hx0 : 0 ≤ x := by
      by_contra hc
      have := (h2.wall_neg (Ioo_subset_Icc_self hx) (not_le.1 hc)).1
      rw [he] at this
      linarith
    show gR f t (rightImg _ p.1 t) = rightImg _ (carry A B l r p.1) (s t)
    rw [← he, carry_wall h2.hA h2.out (Ioo_subset_Icc_self hx)]
    exact H.corr_right ⟨hx0, hx.2⟩ ht
  · obtain ⟨i, hi⟩ := mem_right hp
    have hp0 : 0 ≤ p.1 := hi ▸ hordA.2.2.2 i
    have hp1 : A.wall r ≤ p.1 := by
      by_contra hc
      exact hn ⟨h2.setup.Al.trans_le hp0, not_le.1 hc⟩
    have h3 := H.gap_right ht
    have h4 := rightImg_mono_index h2.wa t.coe_nonneg hp1
    rw [abs_sub_comm]
    exact (by linarith : K⁻¹ ≤ rightImg a.toDrive.realDriver p.1 t - a.toDrive.realDriver t).trans
      (le_abs_self _)
  · obtain ⟨i, hi⟩ := mem_right hp
    have hp0 : 0 ≤ p.1 := hi ▸ hordB.2.2.2 i
    have hp1 : B.wall r ≤ p.1 := by
      by_contra hc
      exact hn ⟨h2.setup.Bl.trans_le hp0, not_le.1 hc⟩
    rw [abs_sub_comm]
    exact (H.farB_right (H.clock_mono ht) hp1).trans (le_abs_self _)

theorem Smp.side_left {t : ℝ≥0} (ht : t ≤ S) :
    SideAt K (endAt a S (A.wall l) t) (endAt a S (A.wall r) t) (a.toDrive.realDriver t)
      (b.toDrive.realDriver (s t)) (gR f t) A.word.left B.word.left (near A l r) (near B l r)
      (carry A B l r) (fun p => limg a.toDrive.realDriver p t)
      (fun p => limg b.toDrive.realDriver p (s t)) := by
  have h2 := H.two
  have hordA := h2.hA.1.1
  have hordB := h2.hB.1.1
  refine ⟨fun p hp hn => ?_, fun p hp hn => ?_, fun p hp hn => ?_,
    fun φ => mass_left H.hq h2.hN h2.hA h2.hB H.hAB h2.out φ⟩
  · obtain ⟨i, hi⟩ := mem_left hp
    have hp0 : p.1 ≤ 0 := hi ▸ hordA.2.1 i
    refine ⟨H.inside_left hp0 hn.1 ht, ?_⟩
    obtain ⟨x, hx, he⟩ := exists_wall h2.hN h2.hA h2.out hn
    have hx0 : x ≤ 0 := by
      by_contra hc
      have := (h2.wall_pos (Ioo_subset_Icc_self hx) (not_le.1 hc)).1
      rw [he] at this
      linarith
    show gR f t (limg _ p.1 t) = limg _ (carry A B l r p.1) (s t)
    rw [← he, carry_wall h2.hA h2.out (Ioo_subset_Icc_self hx)]
    exact H.corr_left ⟨hx.1, hx0⟩ ht
  · obtain ⟨i, hi⟩ := mem_left hp
    have hp0 : p.1 ≤ 0 := hi ▸ hordA.2.1 i
    have hp1 : p.1 ≤ A.wall l := by
      by_contra hc
      exact hn ⟨not_le.1 hc, hp0.trans_lt h2.setup.Ar⟩
    have h3 := H.gap_left ht
    have h4 := rightImg_mono_index H.wan t.coe_nonneg (neg_le_neg hp1)
    unfold limg at h3 ⊢
    exact (by linarith : K⁻¹ ≤ a.toDrive.realDriver t -
      -rightImg (fun s => -a.toDrive.realDriver s) (-p.1) t).trans (le_abs_self _)
  · obtain ⟨i, hi⟩ := mem_left hp
    have hp0 : p.1 ≤ 0 := hi ▸ hordB.2.1 i
    have hp1 : p.1 ≤ B.wall l := by
      by_contra hc
      exact hn ⟨not_le.1 hc, hp0.trans_lt h2.setup.Br⟩
    exact (H.farB_left (H.clock_mono ht) hp1).trans (le_abs_self _)

/-- **The threshold conditions agree at corresponding times**, the last one included. -/
theorem Smp.thr_iff {t : ℝ≥0} (ht : t ≤ S) :
    ForceWord.ThresholdCondition B.word.ρL B.word.ρR (b.toDrive.realDriver (s t))
        (fun i => limg b.toDrive.realDriver (B.word.xL i) (s t))
        (fun i => rightImg b.toDrive.realDriver (B.word.xR i) (s t)) ↔
      ForceWord.ThresholdCondition A.word.ρL A.word.ρR (a.toDrive.realDriver t)
        (fun i => limg a.toDrive.realDriver (A.word.xL i) t)
        (fun i => rightImg a.toDrive.realDriver (A.word.xR i) t) := by
  have hL : ∀ (u : Word) (g : ℝ → ℝ) (t : ℝ),
      ∑ i ∈ Finset.univ.filter (fun i => limg g (u.xL i) t = g t), u.ρL i =
        msum u.left (fun x => if limg g x t = g t then 1 else 0) := fun u g t =>
    sum_filter_eq_msum u.left (fun i => limg g (u.xL i) t) (g t) (fun x => limg g x t) fun _ => rfl
  unfold ForceWord.ThresholdCondition
  rw [rsum_eq, rsum_eq, hL, hL, (H.side_right ht).thr (H.loc ht), (H.side_left ht).thr (H.loc ht)]

end IGBlueprint.Lib.N4_1Image
