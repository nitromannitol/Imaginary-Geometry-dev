import IGBlueprint.Lib.PrintedR4AGoFamilies
import IGBlueprint.Lib.PrintedR4AGoGermAt

/-!
# The germ of one of the regular lines at a time of a stretch off the real line
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate
open QuantumZipper (H fwdHull)
open InteractingSLE LQGMetric InteractingSLE.Dimension
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin

/-- A point of the line off the real line lies in the hull which it fills. -/
theorem mem_filling {K A : Set ℂ} (h : IsFilling K A) {y : ℂ} (hy : y ∈ A) (him : 0 < y.im) :
    y ∈ K := by
  obtain ⟨⟨z, -, e⟩, -⟩ := h
  by_contra hyK
  have h1 : y ∈ QuantumZipper.H \ K := ⟨him, hyK⟩
  rw [← e] at h1
  exact (connectedComponentIn_subset _ _ h1).2 hy

/-- A stretch of a path which is off the real line has room on both sides. -/
theorem exists_room {f : ℝ → ℂ} {c s t : ℝ} (hf : ContinuousOn f (Iio c)) (hs : 0 < s)
    (hst : s < t) (htc : t < c) (him : ∀ m ∈ Icc s t, 0 < (f m).im) :
    ∃ ε > 0, ∀ m ∈ Icc (s - ε) (t + ε), (0 < m ∧ m < c) ∧ 0 < (f m).im := by
  set S : Set ℝ := Ioo 0 c ∩ f ⁻¹' {w : ℂ | 0 < w.im} with hS
  have hSo : IsOpen S := (hf.mono Ioo_subset_Iio_self).isOpen_inter_preimage isOpen_Ioo
    (isOpen_lt continuous_const continuous_im)
  have hsS : s ∈ S := ⟨⟨hs, hst.trans htc⟩, him s ⟨le_rfl, hst.le⟩⟩
  have htS : t ∈ S := ⟨⟨hs.trans hst, htc⟩, him t ⟨hst.le, le_rfl⟩⟩
  obtain ⟨e1, he1, h1⟩ := Metric.isOpen_iff.1 hSo s hsS
  obtain ⟨e2, he2, h2⟩ := Metric.isOpen_iff.1 hSo t htS
  have m0 := lt_min he1 he2
  refine ⟨min e1 e2 / 2, by positivity, fun m hm => ?_⟩
  have m1 := min_le_left e1 e2
  have m2 := min_le_right e1 e2
  rcases lt_or_ge m s with hms | hms
  · refine h1 ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hm.1], by linarith⟩
  rcases le_or_gt m t with hmt | hmt
  · exact ⟨⟨hs.trans_le hms, hmt.trans_lt htc⟩, him m ⟨hms, hmt⟩⟩
  · refine h2 ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [hm.2]⟩

/-- At a time of a stretch at which the line is off the real line, off the cut set and in the
domain where the two fields agree, one of the regular lines from the base points has the germ of
the line. -/
theorem germ_step {k α β x θ : ℝ} {z : ℂ} (hk : 0 < k) (hz : 0 < z.im) {b : Steps}
    {p0 : ℂ} (hp0def : p0 = z - x) {B : ℕ → TravelDisk}
    (hBsurj : ∀ (q : ℚ × ℚ) (ρ : ℚ), 0 < (ρ : ℝ) →
      closedBall (p0 + ratC q) (3 * (ρ : ℝ)) ⊆ {w : ℂ | 0 < w.im ∧ w ≠ p0} →
      ∃ j, B j = ⟨p0 + ratC q, ρ⟩)
    {d u : ℕ → ℂ} (hulog : ∀ m, d m ≠ p0 → ∀ l, exp l = d m - p0 → ∃ i, u i = l)
    {f : DistOn upperHalfPlaneOpens} {g : HField} {X : Stage} (hηc : Continuous X.η)
    (hpieces : ∀ j, ∀ r u v : ℝ≥0, r < u → u < v → (v : ℝ≥0∞) < X.life →
      X.η '' Icc r v ⊆ points (B j).inside →
      ∃ i, d i ∈ points (B j).inside ∧ ∃ s ∈ Ioo r u, ∃ e : Curve, e.Nontrivial ∧
        e.finish = pt (X.η s) ∧
        (e.join ((X.segment v).after (X.segment s))).Prefix
          ((B j).launch k θ (d i) (shift g (-(θ * chi k)))) ∧
        (e.join ((X.segment v).after (X.segment s))).trace ⊆ pt '' points (B j).inside)
    (hl : ∀ i, (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
        (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0
          (Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) f))).continuation
        (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0
          (Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) f)))
    {p : ℕ → ℂ} {n : ℕ} (hpz : p 0 = p0) {K : ℂ → ℝ} (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) {O : Opens ℂ}
    (hOH : O ≤ upperHalfPlaneOpens)
    (hres : restrictField O (g + smoothDist upperHalfPlaneOpens
      (fun y => mirrorPart α β p0 y - K y)) = restrictField O f)
    {r : ℝ} (hr0 : 0 < r) {T1 b2n : ℝ≥0} (hrT1 : r.toNNReal < T1) (hT12 : T1 < b2n)
    (hlife : (b2n : ℝ≥0∞) < X.life) {ξ : ℝ≥0 → ℂ} (htr : ∀ v < b2n, ξ v = X.η v)
    (hinjX : InjOn X.η (Icc 0 T1)) (hy1 : 0 < (ξ r.toNNReal).im)
    (hy2 : ξ r.toNNReal ∉ cutSet p n)
    (hy3 : ∀ᶠ v in 𝓝 (ξ r.toNNReal), K v = lineK α β p n v) (hy4 : ξ r.toNNReal ∈ O) :
    ∃ i, ∃ q' : ℝ, 0 < q' ∧
      Germ (fun m => exp ((lineSheet p n).log (ξ m.toNNReal - p0)))
        (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
          (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0
            (Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) f))).pos r q' ∧
      (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
          (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0
            (Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) f))).u q'
        = (lineSheet p n).log (ξ r.toNNReal - p0) := by
  have hp0 : 0 < p0.im := by simp [hp0def, hz]
  set rn : ℝ≥0 := r.toNNReal with hrn
  have hrnR : (rn : ℝ) = r := Real.coe_toNNReal _ hr0.le
  set y : ℂ := ξ rn with hy
  set G : Set ℂ := {w | 0 < w.im} ∩ (cutSet p n)ᶜ ∩ interior {v | K v = lineK α β p n v}
    ∩ (O : Set ℂ) with hGdef
  have hGo : IsOpen G := (((isOpen_lt continuous_const continuous_im).inter
    isClosed_cutSet.isOpen_compl).inter isOpen_interior).inter O.isOpen
  have hyG : y ∈ G := by
    exact ⟨⟨⟨hy1, hy2⟩, mem_interior_iff_mem_nhds.2 hy3⟩, hy4⟩
  obtain ⟨q', ρ, hρ, hdist, hball⟩ := exists_disk p0 hGo hyG
  have hGoff : G ⊆ {w : ℂ | 0 < w.im ∧ w ≠ p0} := fun w hw =>
    ⟨hw.1.1.1, fun e => hw.1.1.2 (by
      rw [e, ← hpz]; exact mem_cutSet_of_le (Nat.zero_le n))⟩
  obtain ⟨j, hj⟩ := hBsurj q' ρ hρ (hball.trans hGoff)
  have hin_j : points (B j).inside = ball (p0 + ratC q') ρ := by
    rw [hj]; exact isOpen_ball.interior_eq
  have hcol_j : points (B j).collar = ball (p0 + ratC q') (2 * ρ) := by
    rw [hj]; exact isOpen_ball.interior_eq
  have hcolG : points (B j).collar ⊆ G := by
    rw [hcol_j]
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  have hinG : points (B j).inside ⊆ G := by
    rw [hin_j]
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  have hyb : y ∈ points (B j).inside := by rw [hin_j]; exact mem_ball.2 hdist
  -- the piece of the sampled line in the disc
  have hrb2 : rn < b2n := hrT1.trans hT12
  have hηy : X.η rn = y := (htr rn hrb2).symm
  have hnear : X.η ⁻¹' points (B j).inside ∈ 𝓝 rn := by
    refine hηc.continuousAt.preimage_mem_nhds ?_
    rw [hηy, hin_j]
    exact isOpen_ball.mem_nhds (mem_ball.2 hdist)
  obtain ⟨e1, he1, hball1⟩ := Metric.mem_nhds_iff.1 hnear
  have hrn0 : 0 < rn := Real.toNNReal_pos.2 hr0
  set δ : ℝ≥0 := min (e1 / 2).toNNReal (min (rn / 2) (T1 - rn)) with hδdef
  have hδ : 0 < δ := lt_min (Real.toNNReal_pos.2 (by linarith))
    (lt_min (by positivity) (tsub_pos_of_lt hrT1))
  have hδ1 : (δ : ℝ) ≤ e1 / 2 := by
    have := NNReal.coe_le_coe.2 (min_le_left (e1 / 2).toNNReal (min (rn / 2) (T1 - rn)))
    rwa [← hδdef, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ e1 / 2)] at this
  have hδr : 2 * δ ≤ rn := by
    have h1 : δ ≤ rn / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [← NNReal.coe_le_coe] at h1 ⊢
    push_cast at h1 ⊢
    linarith
  have hrδ : rn + δ ≤ T1 := by
    have h1 : δ ≤ T1 - rn := (min_le_right _ _).trans (min_le_right _ _)
    calc rn + δ ≤ rn + (T1 - rn) := by gcongr
      _ = T1 := add_tsub_cancel_of_le hrT1.le
  have hδrn : δ ≤ rn := le_trans (le_mul_of_one_le_left' one_le_two) hδr
  have himg : X.η '' Icc (rn - δ) (rn + δ) ⊆ points (B j).inside := by
    rintro _ ⟨m, hm', rfl⟩
    refine hball1 (show m ∈ ball rn e1 from ?_)
    have h1 := NNReal.coe_le_coe.2 hm'.1
    have h2 := NNReal.coe_le_coe.2 hm'.2
    rw [NNReal.coe_sub hδrn] at h1
    rw [NNReal.coe_add] at h2
    rw [mem_ball, NNReal.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hru : rn - δ < rn - δ / 2 := by
    have h1 : δ / 2 ≤ rn := (NNReal.half_le_self δ).trans hδrn
    rw [← NNReal.coe_lt_coe, NNReal.coe_sub hδrn, NNReal.coe_sub h1, NNReal.coe_div]
    have : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
    push_cast
    linarith
  have huv : rn - δ / 2 < rn + δ :=
    lt_of_le_of_lt tsub_le_self (lt_add_of_pos_right _ hδ)
  have hvlife : ((rn + δ : ℝ≥0) : ℝ≥0∞) < X.life :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hrδ.trans hT12.le)) hlife
  obtain ⟨m, hdm, s0, hs0, e, -, hfin, hpre, htrc⟩ :=
    hpieces j (rn - δ) (rn - δ / 2) (rn + δ) hru huv hvlife himg
  -- the line from the base point
  have hdmG : d m ∈ G := hinG hdm
  have hdmp : d m ≠ p0 := (hGoff hdmG).2
  have hy0 : ∀ i ≤ n, d m - p0 + p 0 - p i ≠ 0 := fun i hi => by
    rw [hpz, sub_add_cancel]
    exact ne_of_notMem_cutSet hdmG.1.1.2 hi
  set cc : ℂ := (lineSheet p n).log (d m - p0) with hcc
  have hecc : exp cc = d m - p0 := exp_lineSheet hy0
  obtain ⟨i, hi⟩ := hulog m hdmp cc hecc
  have hexpu : exp (u i) = d m - p0 := by rw [hi]; exact hecc
  set dd : TravelDisk := ⟨(B j).z - p 0, (B j).r⟩ with hdd
  have hdd' : dd = ⟨ratC q', ρ⟩ := by
    rw [hdd, hj, hpz]; simp only [add_sub_cancel_left]
  have hallow : dd.allowed (around hWin z) := by
    rw [hdd']
    refine ⟨hρ, (ratPoint_iff).2 ⟨q', rfl⟩, ⟨ρ, rfl⟩, ?_⟩
    intro w hw
    have h1 : w ∈ closedBall (ratC q') (3 * ρ) :=
      closure_ball_subset_closedBall (closure_mono interior_subset hw)
    have h2 : w + p0 ∈ closedBall (p0 + ratC q') (3 * ρ) := by
      rw [mem_closedBall, add_comm w p0, dist_add_left]
      exact mem_closedBall.1 h1
    have h3 := hGoff (hball h2)
    refine ⟨N25_1Fin.mem_around.2 (show 0 < (w + z).im from ?_), fun hw0' => h3.2 ?_⟩
    · have h4 := h3.1
      rw [hp0def] at h4
      simpa using h4
    · rw [mem_singleton_iff.1 hw0', zero_add]
  have hwin : exp (u i) ∈ points dd.inside := by
    rw [hdd', hexpu]
    refine interior_maximal subset_rfl isOpen_ball (mem_ball.2 ?_)
    have h1 := hdm
    rw [hin_j, mem_ball] at h1
    rwa [← dist_add_left p0, add_sub_cancel]
  have hgood : ∀ w ∈ points (B j).collar, 0 < w.im ∧ w ∉ cutSet p n ∧ K w = lineK α β p n w :=
    fun w hw => ⟨(hcolG hw).1.1.1, (hcolG hw).1.1.2, interior_subset (s := {v | K v =
      lineK α β p n v}) (hcolG hw).1.2⟩
  obtain ⟨hover, hread⟩ := read_sheet (θ := θ) (α := α) (β := β) hk hK (B j)
    (shift f (-(θ * QuantumZipper.chiC k))) (d m) (by rw [hpz]; exact hp0) hgood
  have hlogu : (lineSheet p n).log (exp (u i)) = u i := by
    rw [hexpu, hi]
  obtain ⟨τ, hτ, hfront⟩ := (hl i).2.1 dd hallow hwin (lineSheet p n) rfl hover hlogu
  have hres' : restrictField O
      (shift f (-(θ * QuantumZipper.chiC k)) - smoothDist upperHalfPlaneOpens
        (fun y => mirrorPart α β (p 0) y - K y))
      = restrictField O (shift g (-(θ * chi k))) := by
    rw [hpz]
    exact restrict_unshift hOH _ hres
  have hmove : moveField (around (B j).collar (d m)) (d m) (θ * chi k)
      (shift f (-(θ * QuantumZipper.chiC k)) - smoothDist upperHalfPlaneOpens
        (fun y => mirrorPart α β (p 0) y - K y))
      = moveField (around (B j).collar (d m)) (d m) (θ * chi k) (shift g (-(θ * chi k))) :=
    moveField_congr_restrict hOH (d m) _
      (fun w hw => (hcolG (N25_1Fin.mem_around.1 hw)).2) hres'
  have hfr : ((offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
        (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0
          (Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) f))).front τ).map
        (translate (p 0)) = (B j).launch k θ (d m) (shift g (-(θ * chi k))) := by
    have hVz : ∀ w ∈ points (around hWin z), w + z ∈ points hWin := fun w hw =>
      N25_1Fin.mem_around.1 hw
    have ewin : around hWin z = around hWin (p 0) := by
      refine Opens.ext (Set.ext fun w => ?_)
      show w ∈ points (around hWin z) ↔ w ∈ points (around hWin (p 0))
      rw [N25_1Fin.mem_around, N25_1Fin.mem_around, hpz, hp0def]
      show 0 < (w + z).im ↔ 0 < (w + (z - x)).im
      simp
    have e1' : moveField (around hWin z) z 0
        (Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) f)
      = moveField (around hWin z) (p 0) 0 (shift f (-(θ * QuantumZipper.chiC k))) :=
    moveField_flowField (by rw [hpz, hp0def]) hVz f
    rw [hfront]
    conv_lhs => rw [e1']
    rw [read_moveField_window ewin, hexpu, ← hpz, hread]
    rw [map_translate_translate, add_sub_cancel, hmove]
    rfl
  obtain ⟨q'', hq'', hgerm, hlogq⟩ := germ_at (α := α) (β := β) (θ := θ) (κ := k) (p := p) (n := n)
    (X := X) hηc hinjX hδ hδr hrδ (B := B j) (G := G) hinG
    (fun w hw => ⟨hw.1.1.1, by rw [hpz]; exact (hGoff hw).2, hw.1.1.2⟩)
    (zz := d m) hs0 rfl hfin hpre htrc (a := offGraph (.proper (around hWin z)
      (fun w => mirrorMean b α β z (w + z))) (Seed.flow k α β) (u i) (θ * chi k)
      (moveField (around hWin z) z 0
      (Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) f))) (hl i).1 (by rw [hpz]; exact hexpu)
    (by rw [hpz]; exact hi) hτ hfr
  rw [hpz, hrnR] at hgerm
  refine ⟨i, q'', hq'', germ_congr hgerm ?_, ?_⟩
  · have hrc : r < (b2n : ℝ) := by
      rw [← hrnR]; exact_mod_cast hrT1.trans hT12
    filter_upwards [Ioo_mem_nhds hr0 hrc] with m' hm'
    have h1 : m'.toNNReal < b2n := (Real.toNNReal_lt_iff_lt_coe hm'.1.le).2 hm'.2
    show exp ((lineSheet p n).log (ξ m'.toNNReal - p0))
      = exp ((lineSheet p n).log (X.η m'.toNNReal - p0))
    rw [htr _ h1]
  · rw [hlogq, hpz, hηy]

end IGBlueprint.PrintedIV.R4A
