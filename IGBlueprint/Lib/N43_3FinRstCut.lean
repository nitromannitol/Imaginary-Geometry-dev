import IGBlueprint.Lib.N43_3FinRstOrd

/-!
# Node 43.3, the restart: the slit chart and the ray

`Cut` collects what the slit chart `F` of the first arc satisfies; `exists_cut` proves it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge)
open IGBlueprint.Lib.N25_6Fin (Alive)
open SupercriticalConformalCovariance (IsConformalBijection)
local notation "QH" => QuantumZipper.H

variable {l : ArmSlit} {c : Curve} {z : ℂ} {γ : Ray} {x : ℝ}

/-- **The points of the arc.** -/
theorem Run.mem_trace (hr : Run z γ c x) (w : ℂ) :
    w ∈ c.finiteTrace ↔ w = z ∨ w = x ∨ ∃ t ∈ Alive (around hWin z) γ, w = N43_1Fin.pos hWin z γ t := by
  obtain ⟨φ, E, hw, hclk, hc, -⟩ := hr.walk
  have h0 : w ∈ c.finiteTrace ↔ ∃ u : I, whl z (N43_1Fin.pos hWin z γ) (realPt x) φ u = pt w := by
    show pt w ∈ c.trace ↔ _
    rw [hc, N15_3G1Cut.trace_ofRaw]; rfl
  rw [h0]
  constructor
  · rintro ⟨u, hu⟩
    rcases u.2.1.eq_or_lt with h1 | h1
    · rw [← h1, whl_zero] at hu; exact Or.inl (OnePoint.coe_injective hu).symm
    rcases u.2.2.eq_or_lt with h2 | h2
    · rw [h2, whl_one] at hu; exact Or.inr (Or.inl (OnePoint.coe_injective hu).symm)
    · rw [whl_mid ⟨h1, h2⟩] at hu
      exact Or.inr (Or.inr ⟨_, hclk.maps ⟨h1, h2⟩, (OnePoint.coe_injective hu).symm⟩)
  · rintro (rfl | rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, whl_zero⟩
    · exact ⟨1, whl_one⟩
    · obtain ⟨h1, h2⟩ := hclk.back t ht
      exact ⟨⟨E t, h1.1.le, h1.2.le⟩, by rw [show ((⟨E t, h1.1.le, h1.2.le⟩ : I) : ℝ) = E t from rfl, whl_mid h1, h2]⟩

theorem Run.compact (hr : Run z γ c x) : IsCompact c.finiteTrace := by
  obtain ⟨φ, E, hw, hclk, hc, -⟩ := hr.walk
  set g := whole z (N43_1Fin.pos hWin z γ) (realPt x) φ hw with hg
  have hfin : ∀ u, ∃ w : ℂ, g u = pt w := fun u => by
    show ∃ w : ℂ, whl z (N43_1Fin.pos hWin z γ) (realPt x) φ u = pt w
    unfold whl; split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
  have h1 : Continuous fun u => value (g u) := continuous_iff_continuousAt.2 fun u => by
    obtain ⟨w, hw'⟩ := hfin u
    exact ContinuousAt.comp (N4_5.continuousAt_value (by rw [hw']; exact OnePoint.coe_ne_infty _)) g.continuous.continuousAt
  have h2 : c.finiteTrace = range fun u => value (g u) := by
    ext w
    show pt w ∈ c.trace ↔ _
    rw [hc, N15_3G1Cut.trace_ofRaw]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u, by simp only [hu]; rfl⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨w, hw'⟩ := hfin u
      exact ⟨u, by simp only [hw']; rfl⟩
  rw [h2]; exact isCompact_range h1

theorem Run.injX (hr : Run z γ c x) : InjOn (N43_1Fin.pos hWin z γ) (Alive (around hWin z) γ) ∧
    ∀ t ∈ Alive (around hWin z) γ, N43_1Fin.pos hWin z γ t ≠ z := by
  obtain ⟨φ, E, hw, hclk, hc, hi⟩ := hr.walk
  have h1 : ∀ t (ht : t ∈ Alive (around hWin z) γ), whole z (N43_1Fin.pos hWin z γ) (realPt x) φ hw
      ⟨E t, (hclk.back t ht).1.1.le, (hclk.back t ht).1.2.le⟩ = pt (N43_1Fin.pos hWin z γ t) := fun t ht => by
    show whl z (N43_1Fin.pos hWin z γ) (realPt x) φ (E t) = _
    rw [whl_mid (hclk.back t ht).1, (hclk.back t ht).2]
  constructor
  · intro s hs t ht hst
    have h2 := hi ((h1 s hs).trans ((congrArg pt hst).trans (h1 t ht).symm))
    have h3 : E s = E t := congrArg Subtype.val h2
    rw [← (hclk.back s hs).2, ← (hclk.back t ht).2, h3]
  · intro t ht h
    have h2 : whole z (N43_1Fin.pos hWin z γ) (realPt x) φ hw ⟨E t, (hclk.back t ht).1.1.le, (hclk.back t ht).1.2.le⟩ =
        whole z (N43_1Fin.pos hWin z γ) (realPt x) φ hw 0 := by
      rw [h1 t ht, h]
      show _ = whl z (N43_1Fin.pos hWin z γ) (realPt x) φ 0
      rw [whl_zero]
    have h3 : E t = 0 := congrArg Subtype.val (hi h2)
    exact (hclk.back t ht).1.1.ne' h3

/-- **What the slit chart does.** Here `τ t` is the time of the ray at the point `F t`. -/
structure Cut (l : ArmSlit) (z : ℂ) (γ : Ray) (x : ℝ) (τ : ℝ → ℝ) : Prop where
  near : NearId (localCoord l.f)
  up : MapsTo (localCoord l.f) QH QH
  off : ∀ y ∈ QH, localCoord l.f y ≠ z ∧ ∀ t ∈ Alive (around hWin z) γ, localCoord l.f y ≠ N43_1Fin.pos hWin z γ t
  opening : l.opening < 0
  seed_pos : 0 < l.seed
  seed_lt : l.seed < l.other
  atOpen : localCoord l.f l.opening = 0
  atSeed : localCoord l.f l.seed = z
  atEnd : ∀ d, localCoord l.f (ArmSlitEnd l d) = x
  time : ∀ t ∈ Ioo 0 l.other, t ≠ l.seed → τ t ∈ Alive (around hWin z) γ ∧ localCoord l.f t = N43_1Fin.pos hWin z γ (τ t)
  pastL : ∀ t ∈ Ioo l.seed l.other, ∀ t' ∈ Icc l.seed t, localCoord l.f t' = z ∨
    ∃ r ≤ τ t, localCoord l.f t' = N43_1Fin.pos hWin z γ r
  pastR : ∀ t ∈ Ioo 0 l.seed, ∀ t' ∈ Icc t l.seed, localCoord l.f t' = z ∨
    ∃ r ≤ τ t, localCoord l.f t' = N43_1Fin.pos hWin z γ r

/-- The past of the plane ray is a part of the arc. -/
theorem trace_sub (hr : Run z γ c x) {e : PlaneRay} (he : Fine e) {q : ℝ} (hR : N27_1Fin.Reads hWin z γ e q) {w : ℂ} :
    w - z ∈ e.trace q ↔ w = z ∨ ∃ t ≤ q, w = N43_1Fin.pos hWin z γ t := by
  have h1 : ∀ t ≤ q, e.η t + z = N43_1Fin.pos hWin z γ t := fun t ht => by
    rw [← hR.pos (k := 0) (θ := 0) he ht, N43_1Fin.ray_pos_eq hr.fine (hR.low (k := 0) (θ := 0) ht)]
  show w - z = 0 ∨ w - z ∈ e.η '' Iic q ↔ _
  rw [sub_eq_zero]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by rw [← h1 t ht, h]; ring⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [← h1 t ht]; ring⟩

/-- The chart is not the seed on an interval. -/
theorem not_seed {F : ℂ → ℂ} (hF : NearId F) {e : PlaneRay} {q : ℝ} (he : Fine e) (hm : ∀ y ∈ QH, F y - z ∉ e.trace q) {a b : ℝ}
    (hab : a < b) (h : ∀ t ∈ Ioo a b, F t = z) : False := by
  obtain ⟨gL, ζ, Z, hf⟩ := exists_frm hF he hm (a := a) (b := b) fun t ht => by
    rw [h t ht, sub_self]; exact zero_mem_trace e q
  have hns : ∀ t ∈ Ioo a b, ∃ k : ℤ, Z t + 2 * π * k + e.U q = -e.X q := fun t ht => start_angle he fun hvs => by
    have h1 := hf.value he ht hvs
    rw [h t ht, sub_self] at h1
    exact Complex.exp_ne_zero _ h1.symm
  obtain ⟨t₀, ht₀⟩ := exists_between hab
  have h1 := (hf.edge.cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)).eventually (ball_mem_nhds (Z t₀) (by positivity : 0 < 2 * π))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨t₁, h3, h4⟩ : ∃ t₁, t₀ < t₁ ∧ t₁ < min b (t₀ + ε) := exists_between (lt_min ht₀.2 (by linarith))
  have ht₁ : t₁ ∈ Ioo a b := ⟨ht₀.1.trans h3, h4.trans_le (min_le_left _ _)⟩
  have h5 := h2 (y := t₁) (by rw [Real.dist_eq, abs_lt]; have := h4.trans_le (min_le_right b (t₀ + ε)); constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at h5
  have h6 := hf.edge.mono ht₀ ht₁ h3
  obtain ⟨k₀, hk₀⟩ := hns t₀ ht₀
  obtain ⟨k₁, hk₁⟩ := hns t₁ ht₁
  have h7 : Z t₁ - Z t₀ = 2 * π * ((k₀ - k₁ : ℤ) : ℝ) := by push_cast; linarith
  have hpi := Real.pi_pos
  have h8 : (0 : ℝ) < ((k₀ - k₁ : ℤ) : ℝ) := by
    by_contra hcon; rw [not_lt] at hcon; nlinarith
  have h9 : ((k₀ - k₁ : ℤ) : ℝ) < 1 := by
    by_contra hcon; rw [not_lt] at hcon; nlinarith [h5.2]
  have h10 : (0 : ℤ) < k₀ - k₁ := by exact_mod_cast h8
  have h11 : k₀ - k₁ < (1 : ℤ) := by exact_mod_cast h9
  omega

/-- The parameter of a point of the left side. -/
theorem parL (h : l.seed < l.other) (t : ℝ) : sidePt l .left ((t - l.seed) / (l.other - l.seed)) = t := by
  have h0 : l.other - l.seed ≠ 0 := by linarith
  show l.seed + (t - l.seed) / (l.other - l.seed) * (l.other - l.seed) = t
  rw [div_mul_cancel₀ _ h0]; ring

/-- The parameter of a point of the right side. -/
theorem parR (h : 0 < l.seed) (t : ℝ) : sidePt l .right ((l.seed - t) / l.seed) = t := by
  show l.seed + (l.seed - t) / l.seed * (0 - l.seed) = t
  rw [zero_sub, mul_neg, div_mul_cancel₀ _ h.ne']; ring

/-- The chart is not constant at a real point on an interval. -/
theorem not_end {F : ℂ → ℂ} (hF : NearId F) (hup : MapsTo F QH QH) {a b x : ℝ} (hab : a < b) (h : ∀ t ∈ Ioo a b, F t = x) : False := by
  obtain ⟨Λ, hΛ⟩ := hF.exists_secArg
  have hmono := (outer hF hup hΛ (a := a) (b := b) fun t ht => by rw [h t ht]; simp).1
  obtain ⟨t₁, ht₁⟩ := exists_between hab
  obtain ⟨t₂, ht₂⟩ := exists_between ht₁.2
  have h' := hmono ht₁ ⟨ht₁.1.trans ht₂.1, ht₂.2⟩ ht₂.1
  simp only [h t₁ ht₁, h t₂ ⟨ht₁.1.trans ht₂.1, ht₂.2⟩, lt_irrefl] at h'

/-- An interval at the seed, from parameters. -/
theorem seed_int (h7 : 0 < l.seed) (h8 : l.seed < l.other) (d : Side) {u : ℝ} (hu : 0 < u) : ∃ a b : ℝ, a < b ∧
    ∀ t ∈ Ioo a b, ∃ u' ∈ Icc 0 u, sidePt l d u' = t := by
  have h0 : 0 < l.other - l.seed := by linarith
  cases d
  · refine ⟨l.seed, sidePt l .left u, ?_, fun t ht => ⟨_, ⟨div_nonneg (by linarith [ht.1]) h0.le, ?_⟩, parL h8 t⟩⟩
    · show l.seed < l.seed + u * (l.other - l.seed); nlinarith
    · have ht2 : t < l.seed + u * (l.other - l.seed) := ht.2
      rw [div_le_iff₀ h0]; linarith
  · refine ⟨sidePt l .right u, l.seed, ?_, fun t ht => ⟨_, ⟨div_nonneg (by linarith [ht.2]) h7.le, ?_⟩, parR h7 t⟩⟩
    · show l.seed + u * (0 - l.seed) < l.seed; nlinarith
    · have ht2 : l.seed + u * (0 - l.seed) < t := ht.1
      rw [div_le_iff₀ h7]; linarith

/-- An interval at the end, from parameters. -/
theorem end_int (h7 : 0 < l.seed) (h8 : l.seed < l.other) (d : Side) {u : ℝ} (hu : u < 1) : ∃ a b : ℝ, a < b ∧
    ∀ t ∈ Ioo a b, ∃ u' ∈ Icc u 1, sidePt l d u' = t := by
  have h0 : 0 < l.other - l.seed := by linarith
  cases d
  · refine ⟨sidePt l .left u, l.other, ?_, fun t ht => ⟨_, ⟨?_, by rw [div_le_one h0]; linarith [ht.2]⟩, parL h8 t⟩⟩
    · show l.seed + u * (l.other - l.seed) < l.other; nlinarith
    · have ht2 : l.seed + u * (l.other - l.seed) < t := ht.1
      rw [le_div_iff₀ h0]; linarith
  · refine ⟨0, sidePt l .right u, ?_, fun t ht => ⟨_, ⟨?_, by rw [div_le_one h7]; linarith [ht.1]⟩, parR h7 t⟩⟩
    · show 0 < l.seed + u * (0 - l.seed); nlinarith
    · have ht2 : t < l.seed + u * (0 - l.seed) := ht.2
      rw [le_div_iff₀ h7]; linarith

/-- **The chart and the ray.** -/
theorem exists_cut (hg : Good l c) (hr : Run z γ c x) (hz : z ∈ H)
    (hpl : ∃ (q : ℝ) (e : PlaneRay), Fine e ∧ N27_1Fin.Reads hWin z γ e q) :
    (∃ τ, Cut l z γ x τ) ∧ IsConformalBijection (localCoord l.f) QH (QH \ c.finiteTrace) := by
  set F := localCoord l.f with hFd
  have hXH : ∀ t ∈ Alive (around hWin z) γ, N43_1Fin.pos hWin z γ t ∈ H := (path_of_fine hr.fine).maps
  have he0 : half \ c.trace = pt '' (QH \ (c.finiteTrace ∩ QH)) := by
    ext p
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h2⟩; exact ⟨w, ⟨hw, fun h => h2 h.1⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h2⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, fun h => h2 ⟨h, hw⟩⟩
  obtain ⟨h1, h2, ⟨c₀, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hg
  obtain ⟨hF, hconf, hval⟩ := near_of (K := c.finiteTrace ∩ QH) (by rw [← he0]; exact h1)
    (hr.compact.isBounded.subset inter_subset_left) inter_subset_right h3
  have hconf' : IsConformalBijection F QH (QH \ c.finiteTrace) := by
    have : QH \ (c.finiteTrace ∩ QH) = QH \ c.finiteTrace := by ext w; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rwa [this] at hconf
  have hup : MapsTo F QH QH := fun y hy => (hconf'.2.mapsTo hy).1
  have hoff : ∀ y ∈ QH, F y ≠ z ∧ ∀ t ∈ Alive (around hWin z) γ, F y ≠ N43_1Fin.pos hWin z γ t := fun y hy =>
    ⟨fun h => (hconf'.2.mapsTo hy).2 ((hr.mem_trace _).2 (Or.inl h)), fun t ht h =>
      (hconf'.2.mapsTo hy).2 ((hr.mem_trace _).2 (Or.inr (Or.inr ⟨t, ht, h⟩)))⟩
  obtain ⟨q, e, he, hR⟩ := hpl
  have hm : ∀ y ∈ QH, F y - z ∉ e.trace q := fun y hy h => by
    rcases (trace_sub hr he hR).1 h with h | ⟨t, ht, h⟩
    · exact (hoff y hy).1 h
    · exact (hoff y hy).2 t (hR.low (k := 0) (θ := 0) ht) h
  have key : ∀ d, _ := fun d => side_time ⟨h1, h2, ⟨c₀, h3⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ hr hz hval d
    (fun u hu h => by
      obtain ⟨a, b, hab, h'⟩ := seed_int h7 h8 d hu.1
      refine not_seed hF he hm hab fun t ht => ?_
      obtain ⟨u', hu', rfl⟩ := h' t ht
      exact h u' hu') (fun u hu h => by
      obtain ⟨a, b, hab, h'⟩ := end_int h7 h8 d hu.2
      refine not_end (x := x) hF hup hab fun t ht => ?_
      obtain ⟨u', hu', rfl⟩ := h' t ht
      exact h u' hu')
  have h0 : 0 < l.other - l.seed := by linarith
  have hu1 : ∀ t ∈ Ioo l.seed l.other, (t - l.seed) / (l.other - l.seed) ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨div_pos (by linarith [ht.1]) h0, by rw [div_lt_one h0]; linarith [ht.2]⟩
  have hu2 : ∀ t ∈ Ioo 0 l.seed, (l.seed - t) / l.seed ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨div_pos (by linarith [ht.2]) h7, by rw [div_lt_one h7]; linarith [ht.1]⟩
  have hL := (key .left).2.2
  have hR' := (key .right).2.2
  have htime : ∀ t ∈ Ioo 0 l.other, t ≠ l.seed → ∃ r ∈ Alive (around hWin z) γ, F t = N43_1Fin.pos hWin z γ r ∧
      (∀ t' ∈ Icc l.seed t, F t' = z ∨ ∃ r' ≤ r, F t' = N43_1Fin.pos hWin z γ r') ∧
      ∀ t' ∈ Icc t l.seed, F t' = z ∨ ∃ r' ≤ r, F t' = N43_1Fin.pos hWin z γ r' := fun t ht hts => by
    rcases lt_or_gt_of_ne hts with h | h
    · obtain ⟨r, a1, a2, a3⟩ := hR' _ (hu2 t ⟨ht.1, h⟩)
      rw [parR h7] at a2
      refine ⟨r, a1, a2, fun t' ht' => absurd (ht'.1.trans ht'.2) (not_le.2 h), fun t' ht' => ?_⟩
      have := a3 ((l.seed - t') / l.seed) ⟨div_nonneg (by linarith [ht'.2]) h7.le, by
        rw [div_le_div_iff_of_pos_right h7]; linarith [ht'.1]⟩
      rwa [parR h7] at this
    · obtain ⟨r, a1, a2, a3⟩ := hL _ (hu1 t ⟨h, ht.2⟩)
      rw [parL h8] at a2
      refine ⟨r, a1, a2, fun t' ht' => ?_, fun t' ht' => absurd (ht'.1.trans ht'.2) (not_le.2 h)⟩
      have := a3 ((t' - l.seed) / (l.other - l.seed)) ⟨div_nonneg (by linarith [ht'.1]) h0.le, by
        rw [div_le_div_iff_of_pos_right h0]; linarith [ht'.2]⟩
      rwa [parL h8] at this
  choose! τ t1 t2 t3 t4 using htime
  have hopen : F l.opening = 0 := by
    have h := hval (l.opening : ℂ) (by simp)
    have h' : l.f (pt (l.opening : ℂ)) = pt 0 := h9
    rw [h'] at h
    exact (OnePoint.coe_injective h).symm
  exact ⟨⟨τ, hF, hup, hoff, h6, h7, h8, hopen, (key .left).1, fun d => (key d).2.1,
    fun t ht hts => ⟨t1 t ht hts, t2 t ht hts⟩, fun t ht => t3 t ⟨h7.trans ht.1, ht.2⟩ ht.1.ne',
    fun t ht => t4 t ⟨ht.1, ht.2.trans h8⟩ ht.2.ne⟩, hconf'⟩

end IGBlueprint.Lib.N43_3Fin.Rst
