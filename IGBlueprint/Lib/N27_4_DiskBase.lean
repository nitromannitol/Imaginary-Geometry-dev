import IGBlueprint.Lib.N27_4PocketCut
import IGBlueprint.Lib.N27_4_RefSample
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N17_2Window

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4CapBoundary IGBlueprint.N27_4HeldCut
open QuantumZipper (Hbar)

/-- A path which is finite on the closed parameter interval has a continuous finite part. -/
theorem continuousOn_value_run (c : Curve) (h : ∀ u ∈ Icc (0:ℝ) 1, c.run u = pt (value (c.run u))) :
    ContinuousOn (fun v => value (c.run v)) (Icc 0 1) := by
  intro u hu
  have h1 : ContinuousAt value (c.run u) := by
    rw [h u hu]; exact N1_1.continuousAt_value _
  have h2 : ContinuousAt (fun v => value (c.run v)) u :=
    ContinuousAt.comp h1 (N17_2Window.continuous_run c).continuousAt
  exact h2.continuousWithinAt

theorem finite_of_half (c : Curve) {x : ℝ} (h0 : c.start = realPt x)
    (hm : MapsTo c.run (Ioc 0 1) half) :
    ∀ u ∈ Icc (0:ℝ) 1, c.run u = pt (value (c.run u)) := by
  intro u hu
  rcases hu.1.eq_or_lt with h | h
  · rw [← h, show c.run 0 = realPt x from h0]; rfl
  · obtain ⟨z, -, hz⟩ := hm ⟨h, hu.2⟩
    rw [← hz]; rfl

/-- Card 256. -/
theorem choose_disk_base {k δ_col : ℝ} {e : Side} {g : GatePair} {p : CorridorNestSpec g δ_col}
    {Ψ : Fld p.obsWin → Curve × Curve} {w : Fld p.obsWin} {sx sy : ℝ≥0}
    {f : ℂ → ℂ} {α : ℂ → ℝ} {A B : Stage}
    (hsx : 0 < sx) (hsy : 0 < sy) (hsam : RefSample k e g p sx sy f α A B (Ψ w))
    {Q : Stage} {P : ℂ → ℂ} {X : ℝ → ℝ} {φ : ℝ → ℝ≥0} {s₁ t₀ : ℝ}
    (hc : PocketCut e.opp.sign Q P f (fun v => value ((Ψ w).1.run v))
      (fun v => value ((Ψ w).2.run v)) X φ s₁ t₀)
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo t₀ 1)
    (he : value ((Ψ w).1.run s) = value ((Ψ w).2.run t))
    (ho : value ((Ψ w).1.run s) ∈ points p.obsWin)
    {r : ℝ} (hr : 0 < r)
    (hbank : ∀ x : ℝ, 1 < e.opp.sign * x →
      ∀ y ∈ ball (value ((Ψ w).1.run s)) r, P x = f y →
        y ∈ (fun v => value ((Ψ w).1.run v)) '' Ioo 0 1) :
    let a := fun v => value ((Ψ w).1.run v)
    let b := fun v => value ((Ψ w).2.run v)
    ∃ (D : SepDisk) (m l : ℝ) (K' : Set ℂ) (d : ℝ),
      D.valid ∧ D.cball ⊆ points p.obsWin ∧ a 0 ∉ D.cball ∧ (∀ v ∈ Ioc (0 : ℝ) t₀, b v ∉ D.cball) ∧
      (∀ x : ℝ, 1 < e.opp.sign * x → ∀ y ∈ D.cball, P x = f y → y ∈ a '' Ioo 0 1) ∧
      m ∈ Ioo 0 s ∧ l ∈ Ioo s 1 ∧ MapsTo a (Icc m l) D.ball ∧
      IsCompact K' ∧ K' ⊆ D.ball ∧ K' ⊆ ball D.center ((D.rad : ℝ)/2) ∧
      0 < d ∧ MapsTo P (ball (Q.η (φ t)) d ∩ QuantumZipper.Hbar) (f '' K') ∧
      (∃ ρ > 0, K' ⊆ ball (a s) ρ ∧
        ∀ (i : LocalRecSpec p) (F : ℂ → ℂ), MapsTo F (halfDisk 4) (ball (a s) ρ) →
          l ≤ localRec_uEx Ψ i w → ∃ m : ℕ, ∀ n : ℕ, denseHPt n ∈ halfDisk 4 → ∀ r : ℚ,
            localRec_uEx Ψ i w ≤ (r : ℝ) → (r : ℝ) ≤ 1 →
            1 / ((m : ℝ) + 1) < dist (F (denseHPt n)) (a r)) ∧
      ((D.rad : ℝ) < dist (a 1) D.center ∧ (D.rad : ℝ) < dist (b 1) D.center ∧
        (D.rad : ℝ) < dist (b 0) D.center) := by
  intro a b
  have hx := RefSample.read_x hsam hsx
  have hy := RefSample.read_y hsam hsy
  have hfa := finite_of_half _ hx.2.1 hx.2.2.1
  have hfb := finite_of_half _ hy.2.1 hy.2.2.1
  have hac : ContinuousOn a (Icc 0 1) := continuousOn_value_run _ hfa
  have hbc : ContinuousOn b (Icc 0 1) := continuousOn_value_run _ hfb
  have hai : InjOn a (Icc 0 1) := fun u hu v hv h =>
    hx.1 hu hv (by rw [hfa u hu, hfa v hv]; exact congrArg pt h)
  have hbi : InjOn b (Icc 0 1) := fun u hu v hv h =>
    hy.1 hu hv (by rw [hfb u hu, hfb v hv]; exact congrArg pt h)
  have hsI : s ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hs
  have ht0 : (0:ℝ) < t := hc.t_mem.1.trans_lt ht.1
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, ht.2.le⟩
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have haH : a s ∈ QuantumZipper.H := hc.a_H s hs
  have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have habt : a s = b t := he
  have htI0 : Icc (0:ℝ) t₀ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hc.t_mem.2.le
  set T : Set ℂ := {a 0, a 1, b 1} ∪ b '' Icc 0 t₀ with hT
  have hTc : IsClosed T :=
    (Set.toFinite _).isClosed.union (isCompact_Icc.image_of_continuousOn (hbc.mono htI0)).isClosed
  have hareal : ∀ (c : Curve) (x : ℝ), c.start = realPt x → value (c.run 0) ∉ QuantumZipper.H := by
    intro c x h h'
    rw [show c.run 0 = realPt x from h] at h'
    change (0:ℝ) < (x:ℂ).im at h'
    simp at h'
  have hasT : a s ∉ T := by
    rintro ((h | h | h) | ⟨v, hv, h⟩)
    · exact hareal _ _ hx.2.1 (show a 0 ∈ QuantumZipper.H from h ▸ haH)
    · exact hs.2.ne (hai hsI h1I h)
    · exact ht.2.ne (hbi htI h1I (habt.symm.trans h))
    · have h' := hbi (htI0 hv) htI (h.trans habt)
      linarith [hv.2, ht.1]
  obtain ⟨ε, hε, hU⟩ := Metric.isOpen_iff.1
    (((p.obsWin.isOpen.inter hHo).inter hTc.isOpen_compl).inter (isOpen_ball (x := a s) (ε := r)))
    (a s) ⟨⟨⟨ho, haH⟩, hasT⟩, mem_ball_self hr⟩
  have hTfar : ∀ z ∈ T, ε ≤ dist z (a s) := fun z hz =>
    not_lt.1 fun h => (hU (mem_ball.2 h)).1.2 hz
  obtain ⟨cr, hcr1, hcr2⟩ := exists_rat_btwn (show (a s).re - ε/32 < (a s).re + ε/32 by linarith)
  obtain ⟨ci, hci1, hci2⟩ := exists_rat_btwn (show (a s).im - ε/32 < (a s).im + ε/32 by linarith)
  obtain ⟨rd, hrd1, hrd2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  set D : SepDisk := ⟨cr, ci, rd, rd/8⟩ with hD
  have hrd0 : (0:ℝ) < (rd:ℝ) := by linarith
  have hDr : (D.rad : ℝ) = (rd : ℝ) := rfl
  have hc0 : dist D.center (a s) < ε/16 := by
    have h1 : |(D.center - a s).re| < ε/32 := by
      have : (D.center - a s).re = (cr:ℝ) - (a s).re := rfl
      rw [this, abs_lt]; constructor <;> linarith
    have h2 : |(D.center - a s).im| < ε/32 := by
      have : (D.center - a s).im = (ci:ℝ) - (a s).im := rfl
      rw [this, abs_lt]; constructor <;> linarith
    rw [dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  have hsub : D.cball ⊆ ball (a s) ε := by
    intro z hz
    have h1 : dist z D.center ≤ (rd:ℝ) := hz
    rw [mem_ball]
    linarith [dist_triangle z D.center (a s)]
  have hDv : D.valid := by
    refine ⟨hrd0, ?_, ?_, ?_⟩
    · show (0:ℝ) < ((rd/8 : ℚ) : ℝ)
      push_cast; linarith
    · have h1 : D.center - (rd:ℝ) * Complex.I ∈ D.cball := by
        change dist (D.center - (rd:ℝ) * Complex.I) D.center ≤ (rd:ℝ)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hrd0.le]
      have h2 : 0 < (D.center - (rd:ℝ) * Complex.I).im := (hU (hsub h1)).1.1.2
      have h3 : (D.center - (rd:ℝ) * Complex.I).im = (ci:ℝ) - (rd:ℝ) := by
        simp [SepDisk.center, hD]
      show (rd:ℝ) < (ci:ℝ)
      linarith
    · show ((rd/8 : ℚ) : ℝ) < (rd:ℝ)/4
      push_cast; linarith
  have hfar : ∀ z ∈ T, (rd:ℝ) < dist z D.center := by
    intro z hz
    have h1 := hTfar z hz
    have h2 := dist_triangle z D.center (a s)
    linarith
  have hout : ∀ z ∈ T, z ∉ D.cball := fun z hz h => (hfar z hz).not_ge h
  have hasD : a s ∈ D.ball := by
    change dist (a s) D.center < (rd:ℝ)
    rw [dist_comm]; linarith
  obtain ⟨η, hη, hηa⟩ := Metric.continuousWithinAt_iff.1 (hac s hsI)
    ((rd:ℝ) - dist (a s) D.center) (sub_pos.2 hasD)
  have hm1 : 0 < min η s := lt_min hη hs.1
  have hl1 : 0 < min η (1 - s) := lt_min hη (sub_pos.2 hs.2)
  set m := s - min η s / 2 with hm
  set l := s + min η (1 - s) / 2 with hl
  have hm0 : 0 < m := by have := min_le_right η s; linarith
  have hl2 : l < 1 := by have := min_le_right η (1 - s); linarith
  have hms : m < s := by linarith
  have hsl : s < l := by linarith
  have hmap : MapsTo a (Icc m l) D.ball := by
    intro v hv
    have hvI : v ∈ Icc (0:ℝ) 1 := ⟨hm0.le.trans hv.1, hv.2.trans hl2.le⟩
    have hvs : dist v s < η := by
      rw [Real.dist_eq, abs_lt]
      have := min_le_left η s
      have := min_le_left η (1 - s)
      constructor <;> linarith [hv.1, hv.2]
    have h1 := hηa hvI hvs
    change dist (a v) D.center < (rd:ℝ)
    linarith [dist_triangle (a v) (a s) D.center]
  have hlI : Icc l 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (hm0.le.trans (hms.le.trans hsl.le)) le_rfl
  have hasL : a s ∉ a '' Icc l 1 := by
    rintro ⟨v, hv, h⟩
    have := hai (hlI hv) hsI h
    linarith [hv.1]
  obtain ⟨ρ, hρ, hρL⟩ := Metric.isOpen_iff.1
    (isCompact_Icc.image_of_continuousOn (hac.mono hlI)).isClosed.isOpen_compl (a s) hasL
  set κ := min (ε/32) (ρ/4) with hκ
  have hκ0 : 0 < κ := lt_min (by linarith) (by linarith)
  have hκε : κ ≤ ε/32 := min_le_left _ _
  have hκρ : κ ≤ ρ/4 := min_le_right _ _
  have hKc : ∀ z ∈ closedBall (a s) κ, dist z D.center < (rd:ℝ)/2 := by
    intro z hz
    have h1 := mem_closedBall.1 hz
    have h2 := dist_triangle z (a s) D.center
    rw [dist_comm (a s)] at h2
    linarith
  have hfan : AnalyticAt ℂ f (a s) :=
    (hsam.diff.analyticOnNhd (show IsOpen IGBlueprint.H from hHo)) (a s) haH
  have hopen : 𝓝 (f (a s)) ≤ map f (𝓝 (a s)) := by
    rcases hfan.eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      have h1 : ∀ᶠ z in 𝓝[≠] (a s), f z = f (a s) ∧ z ∈ QuantumZipper.H :=
        nhdsWithin_le_nhds (h.and (hHo.mem_nhds haH))
      obtain ⟨z, ⟨h2, h3⟩, h4⟩ := (h1.and self_mem_nhdsWithin).exists
      exact h4 (hsam.bij.injOn h3 haH h2)
    · exact h
  have himg : f '' closedBall (a s) κ ∈ 𝓝 (f (a s)) :=
    hopen (mem_map.2 (mem_of_superset (closedBall_mem_nhds _ hκ0) (subset_preimage_image _ _)))
  have hPt : P (Q.η (φ t)) = f (a s) := by
    rw [habt]; exact (hc.φ_eq t ht).symm
  have hPc : ContinuousWithinAt P QuantumZipper.Hbar (Q.η (φ t)) :=
    hc.P_cont.continuousWithinAt (hc.η_mem _)
  have hpre : P ⁻¹' (f '' closedBall (a s) κ) ∈ 𝓝[QuantumZipper.Hbar] (Q.η (φ t)) :=
    hPc.preimage_mem_nhdsWithin (by rw [hPt]; exact himg)
  obtain ⟨d, hd, hPd⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  refine ⟨D, m, l, closedBall (a s) κ, d, hDv, fun z hz => (hU (hsub hz)).1.1.1,
    hout _ (Or.inl (Or.inl rfl)), fun v hv => hout _ (Or.inr ⟨v, Ioc_subset_Icc_self hv, rfl⟩),
    fun x hx' y hy' h => hbank x hx' y (hU (hsub hy')).2 h, ⟨hm0, hms⟩, ⟨hsl, hl2⟩, hmap,
    isCompact_closedBall _ _, fun z hz => ?_, fun z hz => hKc z hz, hd, hPd, ?_, ?_⟩
  · change dist z D.center < (rd:ℝ)
    linarith [hKc z hz]
  · refine ⟨ρ/2, by linarith, fun z hz => ?_, fun i F hF hli => ?_⟩
    · rw [mem_ball]
      linarith [mem_closedBall.1 hz]
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt (half_pos hρ)
    refine ⟨n0, fun n hn q hq1 hq2 => hn0.trans ?_⟩
    have h1 : ρ ≤ dist (a q) (a s) :=
      not_lt.1 fun h => hρL (mem_ball.2 h) ⟨q, ⟨hli.trans hq1, hq2⟩, rfl⟩
    have h2 := mem_ball.1 (hF hn)
    have h3 := dist_triangle (a q) (F (denseHPt n)) (a s)
    rw [dist_comm (a q) (F (denseHPt n))] at h3
    linarith
  · exact ⟨hfar _ (Or.inl (Or.inr (Or.inl rfl))), hfar _ (Or.inl (Or.inr (Or.inr rfl))),
      hfar _ (Or.inr ⟨0, ⟨le_rfl, hc.t_mem.1⟩, rfl⟩)⟩

end IGBlueprint.Lib.N27_4
