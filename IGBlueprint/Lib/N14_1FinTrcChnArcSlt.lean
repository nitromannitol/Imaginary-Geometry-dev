import IGBlueprint.Lib.N14_1FinTrcChnDefs
import IGBlueprint.Lib.N66_1FinRTip

/-!
# The chart of a slit, as the arcs of the chain of cuts need it

`Slt Z S`: the chart `Z` of the half plane without the slit `S`, from `S 0 = 0` to the tip `S 1`. The order of the points on a bank, one access
to the tip, injectivity on each bank, every free real point beyond the slit is a value, and what is connected, off the slit and meets the
domain (or comes near the tip) is in the domain. `slt_of`: the stages of `Rat` have such charts at all times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not isOpen_half half_conn)
open IGBlueprint.Lib.N27_4Fin (zipMap trace_eta pt_zip zip_plate zip_eq)
open IGBlueprint.Lib.N65_1Fin (le_top')

local notation "I" => unitInterval

/-- The chart `Z` of the half plane without the slit `S`. -/
structure Slt (Z : SphereMap) (S : ℝ → Sph) : Prop where
  zp : Zp Z
  scont : ContinuousOn S I
  sinj : InjOn S I
  s0 : S 0 = pt 0
  sub : ∀ u ∈ I, S u ∈ closure half ∧ S u ≠ pole
  inf : Z pole = pole
  tip : Z (pt 0) = S 1
  off : ∀ p ∈ half, Z p ∉ S '' I
  bd : ∀ (i : Side) (x : ℝ), x ∈ i.ray → Z (realPt x) ∈ S '' I ∨ ∃ y ∈ i.ray, Z (realPt x) = realPt y ∧ realPt y ∉ S '' I
  ord : ∀ (i : Side) (x x' : ℝ), x ∈ i.ray → x' ∈ i.ray → |x'| ≤ |x| → ∀ r ∈ I, Z (realPt x) = S r → ∃ r' ∈ Icc r 1, Z (realPt x') = S r'
  mono : ∀ (i : Side) (x x' : ℝ), x ∈ i.ray → x' ∈ i.ray → |x| < |x'| → ∀ y, Z (realPt x) = realPt y → realPt y ∉ S '' I →
    ∃ y' ∈ i.ray, Z (realPt x') = realPt y' ∧ realPt y' ∉ S '' I ∧ |y| < |y'|
  uniq : ∀ (i : Side) (x : ℝ), x ∈ i.ray → Z (realPt x) ≠ Z (pt 0)
  inj : ∀ (i : Side) (x x' : ℝ), x ∈ i.ray → x' ∈ i.ray → Z (realPt x) = Z (realPt x') → x = x'
  att : ∀ (i : Side) (y : ℝ), y ∈ i.ray → (∀ y' ∈ i.ray, |y| ≤ |y'| → realPt y' ∉ S '' I) → ∃ x ∈ i.ray, Z (realPt x) = realPt y
  fill : ∀ K : Set Sph, IsPreconnected K → K ⊆ half → (∀ p ∈ K, p ∉ S '' I) → (K ∩ Z '' half).Nonempty → K ⊆ Z '' half
  grab : S 1 ∈ half → ∀ K : Set Sph, IsPreconnected K → K ⊆ half → (∀ p ∈ K, p ∉ S '' I) → S 1 ∈ closure K → K ⊆ Z '' half

theorem abs_ray {i : Side} {y : ℝ} (hy : y ∈ i.ray) : |y| = i.sign * y := by
  cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem ray_abs {i : Side} {x x' : ℝ} (hx : x ∈ i.ray) (hx' : x' ∈ i.ray) (h : |x| = |x'|) : x = x' :=
  N14_1FinTrcFwd.ray_eq hx hx' h

/-- The point `r` of the ray. -/
theorem ray_mk (i : Side) {r : ℝ} (hr : 0 < r) : i.sign * r ∈ i.ray ∧ |i.sign * r| = r := by
  cases i <;> simp [Side.ray, Side.sign, hr, abs_of_pos hr]

variable {w : Word} {a : Stage} {t : ℝ≥0}

/-- The slit on the clock of the unit interval. -/
def slit (a : Stage) (t : ℝ≥0) (u : ℝ) : Sph := pt (a.η ((t : ℝ) * u).toNNReal)

theorem slit_at (ht : 0 < t) {r : ℝ≥0} (hr : r ≤ t) : ∃ u ∈ I, slit a t u = pt (a.η r) ∧ u = r / t := by
  have h0 : (0 : ℝ) < t := ht
  refine ⟨r / t, ⟨by positivity, (div_le_one h0).2 hr⟩, ?_, rfl⟩
  unfold slit; rw [mul_div_cancel₀ _ h0.ne', Real.toNNReal_coe]

theorem slit_le {u : ℝ} (hu : u ∈ I) : ((t : ℝ) * u).toNNReal ≤ t :=
  Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg hu.2)

theorem slit_image (ht : 0 < t) : slit a t '' I = pt '' (a.η '' Icc 0 t) := by
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨_, ⟨zero_le, slit_le hu⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨u, hu, e, -⟩ := slit_at (a := a) ht hr.2
    exact ⟨u, hu, e⟩

theorem slit_trace (h : N42_1Fin.Reg w a) (_ : 0 < t) : slit a t '' I = (a.segment t).trace := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq t
  rw [hR, N19_2.trace_ofRaw]
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, hRu _⟩
  · rintro ⟨u, rfl⟩; exact ⟨u, u.2, (hRu _).symm⟩

theorem segment_slit : a.segment t = Curve.ofFun (slit a t) := rfl

/-- The points between, seen from the nearer point. -/
theorem fib_ray {Z : SphereMap} (hz : Zp Z) {i : Side} {x x' : ℝ} (hx : x ∈ i.ray) (hx' : x' = 0 ∨ x' ∈ i.ray) (h : |x'| < |x|) {p : Sph}
    (hc : ∀ y ∈ i.ray, |x'| < |y| → |y| ≤ |x| → Z (realPt y) = p) : False := by
  have h1 : IsPreconnected (realPt '' {y | y ∈ i.ray ∧ |x'| < |y| ∧ |y| ≤ |x|}) := by
    refine IsPreconnected.image ?_ _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
    refine OrdConnected.isPreconnected ⟨?_⟩
    rintro u ⟨hu, h2, h3⟩ v ⟨hv, h4, h5⟩ y ⟨h6, h7⟩
    have hy : y ∈ i.ray := by
      cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hu hv ⊢ <;> linarith
    refine ⟨hy, ?_⟩
    rw [abs_ray hu, abs_ray hx] at *; rw [abs_ray hv] at *; rw [abs_ray hy]
    cases i <;> simp only [Side.sign] at * <;> constructor <;> linarith
  obtain ⟨m1, m2⟩ := exists_between h
  have hm0 : 0 < m1 := (abs_nonneg _).trans_lt m2.1
  obtain ⟨m3, m4⟩ := ray_mk i hm0
  have h2 := hz.fib p _ (by
    rintro _ ⟨y, ⟨hy, h2, h3⟩, rfl⟩
    exact ⟨real_closed y, hc y hy h2 h3⟩) h1 ⟨x, ⟨hx, h, le_rfl⟩, rfl⟩ ⟨_, ⟨m3, by rw [m4]; exact m2.1, by rw [m4]; exact m2.2.le⟩, rfl⟩
  have := N7_3Fin.realPt_inj h2
  rw [this, m4] at m2
  exact lt_irrefl _ m2.2

theorem tip_mem (h : N42_1Fin.Reg w a) (ht : 0 < t) (hl : a.life = ⊤) : a.zipChart t (pt 0) = slit a t 1 := by
  rw [(h.geo ht (le_top' hl t)).tip, N40_1Fin.seg_finish h]; unfold slit; rw [mul_one, Real.toNNReal_coe]

/-- The domain which is left is a component. -/
theorem zip_comp' (h : Rat w a) (_ : 0 < t) : ∃ z₀, zipMap a t '' H = connectedComponentIn (H \ a.η '' Icc 0 t) z₀ := by
  have hl : (t : ℝ≥0∞) < a.life := by rw [h.life]; exact ENNReal.coe_lt_top
  obtain ⟨⟨z₀, hz₀, hcomp⟩, -⟩ := h.reg.gen.1.2.2 t hl
  refine ⟨z₀, ?_⟩
  have h1 : zipMap a t '' H = a.unzip t '' H := image_congr fun z hz => zip_eq h.reg hl.le hz
  have hW : Continuous a.toDrive.realDriver := h.reg.fr.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, h.reg.zero]
  have h2 : a.unzip t '' H = H \ QuantumZipper.fwdHull a.toDrive.realDriver t := QuantumZipper.RS.image_fwdMapInv_H hW hW0 t.coe_nonneg
  rw [h1, h2]
  exact hcomp.symm

theorem zip_half (h : Rat w a) (ht : 0 < t) : a.zipChart t '' half = pt '' (zipMap a t '' H) := by
  have g := h.reg.geo ht (le_top' h.life t)
  ext p; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, pt_zip g (show (0:ℝ) ≤ z.im from le_of_lt hz)⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (pt_zip g (show (0:ℝ) ≤ z.im from le_of_lt hz)).symm⟩

theorem zip_fill (h : Rat w a) (ht : 0 < t) {K : Set Sph} (hK : IsPreconnected K) (hh : K ⊆ half) (ho : ∀ p ∈ K, p ∉ slit a t '' I)
    (hm : (K ∩ a.zipChart t '' half).Nonempty) : K ⊆ a.zipChart t '' half := by
  obtain ⟨z₀, hz₀⟩ := zip_comp' h ht
  have e : K = pt '' (pt ⁻¹' K) := by
    rw [image_preimage_eq_inter_range, inter_eq_left.2]
    intro p hp; obtain ⟨z, _, rfl⟩ := hh hp; exact ⟨z, rfl⟩
  have hQ : IsPreconnected (pt ⁻¹' K) := by
    rw [e] at hK
    exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 hK
  rw [zip_half h ht, hz₀] at hm ⊢
  obtain ⟨_, hp, ⟨z, hz, rfl⟩⟩ := hm
  rw [e]
  refine image_mono ?_
  rw [connectedComponentIn_eq hz]
  refine hQ.subset_connectedComponentIn hp fun v hv => ⟨?_, fun hv' => ho _ hv ?_⟩
  · obtain ⟨z, hz, e⟩ := hh hv
    exact OnePoint.coe_injective e ▸ hz
  · rw [slit_image ht]; exact ⟨v, hv', rfl⟩

/-- **What comes near the tip is in the domain which is left.** -/
theorem zip_grab (h : Rat w a) (ht : 0 < t) (hq : slit a t 1 ∈ half) {K : Set Sph} (hK : IsPreconnected K) (hh : K ⊆ half)
    (ho : ∀ p ∈ K, p ∉ slit a t '' I) (hcl : slit a t 1 ∈ closure K) : K ⊆ a.zipChart t '' half := by
  have e1 : slit a t 1 = pt (a.η t) := by unfold slit; rw [mul_one, Real.toNNReal_coe]
  have g := h.reg.geo ht (le_top' h.life t)
  have e0 : a.zipChart t (pt 0) = pt (a.η t) := (tip_mem h.reg ht h.life).trans e1
  rw [e1] at hq hcl
  have h0 : (0 : ℝ) < t := ht
  have hle : ∀ {s : ℝ}, s ∈ I → ((t : ℝ) * s).toNNReal ≤ t := fun hs => slit_le hs
  have hT : N59_2Fin.TipArc (a.η '' Icc 0 t) (a.η t) (fun s : ℝ => a.η ((t : ℝ) * s).toNNReal) ∅ := by
    refine ⟨isCompact_empty, (h.reg.cont.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))).continuousOn,
      fun s hs r hr e => ?_, ?_, ?_, fun _ _ => notMem_empty _⟩
    · have h1 := h.reg.inj (le_top' h.life _) (le_top' h.life _) e
      rw [Real.toNNReal_eq_toNNReal_iff (mul_nonneg h0.le hs.1) (mul_nonneg h0.le hr.1)] at h1
      exact mul_left_cancel₀ h0.ne' h1
    · simp
    · rw [empty_union]
      ext z; constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨(r : ℝ) / t, ⟨div_nonneg r.coe_nonneg h0.le, (div_le_one h0).2 (NNReal.coe_le_coe.2 hr.2)⟩, ?_⟩
        show a.η ((t : ℝ) * ((r : ℝ) / t)).toNNReal = _
        rw [mul_div_cancel₀ _ h0.ne', Real.toNNReal_coe]
      · rintro ⟨s, hs, rfl⟩; exact ⟨_, ⟨bot_le, hle hs⟩, rfl⟩
  have hqH : a.η t ∈ H := N17_2Chart.mem_half.1 hq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 N1_1.isOpen_H _ hqH
  obtain ⟨δ', hδ', -, hcon⟩ := hT.local_conn hδ
  have hB : pt '' Metric.ball (a.η t) δ' ∈ 𝓝 (pt (a.η t)) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hδ', rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hzK⟩ := mem_closure_iff_nhds.1 hcl _ hB
  -- a point of the domain near the tip
  obtain ⟨p, hp, hpB⟩ : ∃ p ∈ half, a.zipChart t p ∈ pt '' Metric.ball (a.η t) δ' := by
    have h1 : pt 0 ∈ closure half := by simpa [realPt] using real_closed 0
    have h2 : ContinuousWithinAt (a.zipChart t) half (pt 0) := (g.cont _ h1).mono subset_closure
    have h3 : ∀ᶠ p in 𝓝[half] (pt 0), a.zipChart t p ∈ pt '' Metric.ball (a.η t) δ' := h2.eventually (by rw [e0]; exact hB)
    have : (𝓝[half] (pt 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
    obtain ⟨p, hp, hpH⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨p, hpH, hp⟩
  obtain ⟨b, hb, hbe⟩ := hpB
  have hoff := (g.up hp).2
  rw [← slit_trace h.reg ht, slit_image ht] at hoff
  have hbS : b ∉ a.η '' Icc 0 t := fun hb' => hoff (hbe ▸ ⟨b, hb', rfl⟩)
  have hzS : z ∉ a.η '' Icc 0 t := fun hz' => ho _ hzK (by rw [slit_image ht]; exact ⟨z, hz', rfl⟩)
  have h1 := hcon b ⟨hb, hbS⟩ z ⟨hz, hzS⟩
  have h2 : pt '' connectedComponentIn (Metric.ball (a.η t) δ \ a.η '' Icc 0 t) b ⊆ a.zipChart t '' half := by
    refine zip_fill h ht (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn) ?_ ?_ ⟨pt b, ⟨b, ?_, rfl⟩, p, hp, hbe.symm⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, hball (connectedComponentIn_subset _ _ hv).1, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩ hv'
      rw [slit_image ht] at hv'
      obtain ⟨v', h3, h4⟩ := hv'
      exact (connectedComponentIn_subset _ _ hv).2 (OnePoint.coe_injective h4 ▸ h3)
    · have : z ∈ connectedComponentIn (Metric.ball (a.η t) δ \ a.η '' Icc 0 t) b := h1
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, this⟩)
  exact zip_fill h ht hK hh ho ⟨_, hzK, h2 ⟨z, h1, rfl⟩⟩

end IGBlueprint.Lib.N14_1FinTrc
