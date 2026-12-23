import IGBlueprint.Lib.N14_1FinTrcTrfFlk
import IGBlueprint.Lib.N14_1FinTrcCorArc
import IGBlueprint.Lib.N14_1FinTrcInnDom
import IGBlueprint.Lib.N14_1FinTrcRomTrl
import IGBlueprint.Lib.StrongMarkovChart
import IGBlueprint.Lib.N40_1FinTrace
import QuantumZipper.Proofs.Complex.CaraBdry

/-!
# Node 11.4, a positive chance above the line `w`: paths in the charts of two slits

* `tip_uniq`: the chart of a slit takes only the point `0` to the tip.
* **`move`**: two slits with the same tip, and a set `D` which meets the second one only where it meets the first one. A path in the preimage of `D`
  in the first chart, from a point near `0` to a point far away, gives such a path in the second chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrcPos
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N14_1FinTrcInn (open_image)
open IGBlueprint.Lib.N65_1Fin (le_top')

variable {w w' : Word} {a a' : Stage} {t t' : ℝ≥0}

theorem hbar_real {z : ℂ} (hz : 0 ≤ z.im) (h : ¬ 0 < z.im) : z = (z.re : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

/-- **The tip has one preimage.** -/
theorem tip_uniq (h : Rat w a) (ht : 0 < t) {z : ℂ} (hz : 0 ≤ z.im) (he : zipMap a t z = a.η t) : z = 0 := by
  have hl := le_top' h.life t
  have g := h.reg.geo ht hl
  have P := zip_plate h.reg ht hl
  by_cases h0 : 0 < z.im
  · exfalso
    have h1 := (g.up ⟨z, h0, rfl⟩).2
    rw [← pt_zip g hz, he] at h1
    exact h1 ((trace_eta h.reg ht).2 ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)
  rw [hbar_real hz h0] at he ⊢
  by_contra hne
  have hx : z.re ≠ 0 := fun h => hne (by rw [h, Complex.ofReal_zero])
  have key : ∀ (i : Side) (x' : ℝ), z.re ∈ i.ray → x' ∈ i.ray → |x'| ≤ |z.re| → zipMap a t x' = a.η t := fun i x' h1 h2 h3 => by
    obtain ⟨s, hs, e⟩ := flk_order h ht h1 h2 h3 le_rfl (by
      show a.zipChart t (pt (z.re : ℂ)) = _
      rw [← pt_zip g (real_mem_Hbar _), he])
    have e1 : s = t := le_antisymm hs.2 hs.1
    subst e1
    have e2 : pt (zipMap a s x') = pt (a.η s) := by rw [pt_zip g (real_mem_Hbar _)]; exact e
    exact OnePoint.coe_injective e2
  rcases lt_or_gt_of_ne hx with h1 | h1
  · refine QuantumZipper.CA.Car.not_forall_eq_const_Ioo P.hol P.inj (fun _ _ => rfl) P.cont h1 (a.η t) fun y hy => ?_
    exact key .left y (by simpa [Side.ray, Side.sign] using h1) (by simpa [Side.ray, Side.sign] using hy.2) (by rw [abs_of_neg h1, abs_of_neg hy.2]; linarith [hy.1])
  · refine QuantumZipper.CA.Car.not_forall_eq_const_Ioo P.hol P.inj (fun _ _ => rfl) P.cont h1 (a.η t) fun y hy => ?_
    exact key .right y (by simpa [Side.ray, Side.sign] using h1) (by simpa [Side.ray, Side.sign] using hy.1) (by rw [abs_of_pos h1, abs_of_pos hy.1]; exact hy.2.le)

/-- A point which goes near the tip is near `0`. -/
theorem near_tip (h : Rat w a) (ht : 0 < t) {r : ℝ} (hr : 0 < r) : ∃ ε > 0, ∀ z : ℂ, 0 ≤ z.im → dist (zipMap a t z) (a.η t) < ε → ‖z‖ < r := by
  have P := zip_plate h.reg ht (le_top' h.life t)
  have h1 := P.far.eventually (eventually_gt_atTop (‖a.η t‖ + 1))
  rw [Filter.eventually_inf_principal, ← comap_norm_atTop, Filter.eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hK : IsCompact ({z : ℂ | 0 ≤ z.im} ∩ closedBall 0 R ∩ (ball 0 r)ᶜ) :=
    ((isCompact_closedBall _ _).inter_left hcl).inter_right isOpen_ball.isClosed_compl
  have hI := hK.image_of_continuousOn (P.cont.mono fun z hz => hz.1.1)
  have hn : a.η t ∉ zipMap a t '' ({z : ℂ | 0 ≤ z.im} ∩ closedBall 0 R ∩ (ball 0 r)ᶜ) := by
    rintro ⟨z, hz, e⟩
    rw [tip_uniq h ht hz.1.1 e] at hz
    exact hz.2 (mem_ball_self hr)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hI.isClosed.isOpen_compl _ hn
  refine ⟨min ε 1, lt_min hε one_pos, fun z hz hd => ?_⟩
  by_contra hzr
  by_cases hzR : ‖z‖ ≤ R
  · exact hb (mem_ball.2 (hd.trans_le (min_le_left _ _))) ⟨z, ⟨⟨hz, mem_closedBall_zero_iff.2 hzR⟩, fun h2 => hzr (mem_ball_zero_iff.1 h2)⟩, rfl⟩
  · have h2 := hR _ (not_le.1 hzR).le z rfl hz
    have h3 := hd.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h3
    linarith [norm_sub_norm_le (zipMap a t z) (a.η t)]

/-- A point which goes far away is far away. -/
theorem far_pre (h : Rat w a) (ht : 0 < t) (N : ℝ) : ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R < ‖zipMap a t z‖ → N < ‖z‖ := by
  have P := zip_plate h.reg ht (le_top' h.life t)
  have hcl : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) N).inter_left hcl).exists_bound_of_continuousOn (P.cont.mono fun z hz => hz.1)
  exact ⟨R, fun z hz h1 => not_le.1 fun h2 => (hR z ⟨hz, mem_closedBall_zero_iff.2 h2⟩).not_gt h1⟩

/-- A far point goes far away. -/
theorem far_img (h : Rat w a) (ht : 0 < t) (N : ℝ) : ∃ R : ℝ, ∀ z : ℂ, 0 ≤ z.im → R < ‖z‖ → N < ‖zipMap a t z‖ := by
  have P := zip_plate h.reg ht (le_top' h.life t)
  have h1 := P.far.eventually (eventually_gt_atTop N)
  rw [Filter.eventually_inf_principal, ← comap_norm_atTop, Filter.eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  exact ⟨R, fun z hz h2 => hR _ h2.le z rfl hz⟩

/-- A connected set off the slit which meets the image of the chart is in the image. -/
theorem in_range (hg : a ∈ GoodSt) (h : Rat w a) (ht : 0 < t) {C : Set ℂ} (hC : IsPreconnected C) (hCs : ∀ z ∈ C, 0 < z.im ∧ z ∉ a.η '' Icc 0 t)
    {z : ℂ} (hz : 0 < z.im) (hzC : zipMap a t z ∈ C) : ∀ y ∈ C, ∃ x : ℂ, 0 < x.im ∧ zipMap a t x = y := by
  have g := h.reg.geo ht (le_top' h.life t)
  obtain ⟨U, ⟨z₀, -, rfl⟩, hc⟩ := zipChart_chord hg.2.2.1 hg.2.2.2 hg.1 hg.2.1 ht
  have hb := hc.1.1.2.2.1
  have h1 : pt '' C ⊆ half \ (a.segment t).trace := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, (hCs y hy).1, rfl⟩, fun h2 => (hCs y hy).2 ((trace_eta h.reg ht).1 h2)⟩
  have h2 : pt (zipMap a t z) ∈ connectedComponentIn (half \ (a.segment t).trace) z₀ := by
    rw [pt_zip g hz.le]; exact hb.mapsTo ⟨z, hz, rfl⟩
  have h3 := (hC.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn ⟨_, hzC, rfl⟩ h1
  rw [show ((zipMap a t z : ℂ) : Sph) = pt (zipMap a t z) from rfl, ← connectedComponentIn_eq h2] at h3
  intro y hy
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hb.surjOn (h3 ⟨y, hy, rfl⟩)
  exact ⟨x, hx, OnePoint.coe_injective ((pt_zip g (show 0 ≤ x.im from le_of_lt hx)).trans e)⟩

/-- The points of the half-plane outside a disk form a connected set. -/
theorem outer_conn {M : ℝ} (hM : 0 < M) : IsPreconnected {z : ℂ | 0 < z.im ∧ M < ‖z‖} := by
  have e : {z : ℂ | 0 < z.im ∧ M < ‖z‖} = Complex.exp '' (Ioi (Real.log M) ×ℂ Ioo 0 Real.pi) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := by rintro rfl; exact lt_irrefl _ h1
      refine ⟨Complex.log z, Complex.mem_reProdIm.2 ⟨?_, ?_⟩, Complex.exp_log hz⟩
      · rw [Complex.log_re]; exact Real.log_lt_log hM h2
      · rw [Complex.log_im]
        exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h => h1.ne' (Complex.arg_eq_zero_iff.1 h.symm).2,
          lt_of_le_of_ne (Complex.arg_le_pi z) fun h => h1.ne' (Complex.arg_eq_pi_iff.1 h).2⟩
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hζ
      refine ⟨?_, ?_⟩
      · rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2)
      · rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp hM).1 h1
  rw [e]
  have hc : Convex ℝ (Ioi (Real.log M) ×ℂ Ioo 0 Real.pi) :=
    (convex_halfSpace_re_gt (Real.log M)).inter ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt Real.pi))
  exact hc.isPreconnected.image _ Complex.continuous_exp.continuousOn

/-- All far points are in the image of the chart. -/
theorem far_range (hg : a ∈ GoodSt) (h : Rat w a) (ht : 0 < t) : ∃ M > 0, ∀ y : ℂ, 0 < y.im → M < ‖y‖ → ∃ x : ℂ, 0 < x.im ∧ zipMap a t x = y := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn h.reg.cont.continuousOn
  have hm : 0 < max M 1 := lt_max_of_lt_right one_pos
  obtain ⟨R, hR⟩ := far_img h ht (max M 1)
  have P := zip_plate h.reg ht (le_top' h.life t)
  let z : ℂ := ⟨0, max R 0 + 1⟩
  have hz : 0 < z.im := by show 0 < max R 0 + 1; linarith [le_max_right R 0]
  have hzR : R < ‖z‖ := by
    refine lt_of_lt_of_le ?_ (Complex.im_le_norm z)
    show R < max R 0 + 1; linarith [le_max_left R 0]
  refine ⟨max M 1, hm, fun y h1 h2 => in_range hg h ht (outer_conn hm) (fun z hz => ⟨hz.1, ?_⟩) hz ⟨P.up hz, hR z hz.le hzR⟩ y ⟨h1, h2⟩⟩
  rintro ⟨s, hs, rfl⟩
  exact ((hM s hs).trans (le_max_left M 1)).not_gt hz.2

/-- The inverse of a continuous injective map of an open set of the plane is continuous. -/
theorem inv_cont {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) : ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rintro _ ⟨z, hz, rfl⟩
  have e : ∀ x ∈ U, Function.invFunOn f U (f x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  intro V hV
  rw [e z hz] at hV
  obtain ⟨V', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hV
  have h4 : IsOpen (f '' (U ∩ V')) := open_image (hU.inter h2) (hc.mono inter_subset_left) (hi.mono inter_subset_left)
  refine mem_nhdsWithin_of_mem_nhds (mem_of_superset (h4.mem_nhds ⟨z, ⟨hz, h3⟩, rfl⟩) ?_)
  rintro _ ⟨x, hx, rfl⟩
  show Function.invFunOn f U (f x) ∈ V
  rw [e x hx.1]; exact h1 hx.2

/-- The points of the open half-plane which the chart takes to `D`. -/
def Pre (a : Stage) (t : ℝ≥0) (D : Set ℂ) : Set ℂ := {z | 0 < z.im ∧ zipMap a t z ∈ D}

/-- There are paths in `O` from points near `0` to points far away. -/
def Thr (O : Set ℂ) : Prop := ∀ r > 0, ∀ N : ℝ, ∃ z₁ z₂ : ℂ, ‖z₁‖ < r ∧ N < ‖z₂‖ ∧ JoinedIn O z₁ z₂

/-- **A path in the chart of one slit gives a path in the chart of the other one.** -/
theorem move (hg' : a' ∈ GoodSt) (h : Rat w a) (h' : Rat w' a') (ht : 0 < t) (ht' : 0 < t') (he : a.η t = a'.η t') {D : Set ℂ}
    (hD : ∀ y ∈ D, 0 < y.im → y ∉ a.η '' Icc 0 t → y ∉ a'.η '' Icc 0 t') (hO : Thr (Pre a t D)) : Thr (Pre a' t' D) := by
  intro r hr N
  have hl := le_top' h.life t
  have P := zip_plate h.reg ht hl
  have P' := zip_plate h'.reg ht' (le_top' h'.life t')
  have g := h.reg.geo ht hl
  obtain ⟨ε, hε, n1⟩ := near_tip h' ht' hr
  obtain ⟨R₁, n2⟩ := far_pre h' ht' N
  obtain ⟨M, -, n3⟩ := far_range hg' h' ht'
  obtain ⟨R₂, n4⟩ := far_img h ht (max R₁ M)
  -- the first chart near `0`
  have h0 : zipMap a t 0 = a.η t := by
    have h1 := pt_zip g (z := 0) (le_refl (0 : ℝ))
    rw [g.tip, N40_1Fin.seg_finish h.reg] at h1
    exact OnePoint.coe_injective h1
  obtain ⟨ρ, hρ, n5⟩ := Metric.continuousWithinAt_iff.1 (P.cont 0 (le_refl (0 : ℝ))) ε hε
  obtain ⟨z₁, z₂, b1, b2, hj⟩ := hO ρ hρ R₂
  have i1 := hj.source_mem
  have i2 := hj.target_mem
  let γ := hj.somePath
  have hγ : ∀ s, γ s ∈ Pre a t D := hj.somePath_mem
  -- the image of the path is in the image of the second chart
  have hc : Continuous fun s => zipMap a t (γ s) := by
    rw [← continuousOn_univ]
    exact P.cont.comp γ.continuous.continuousOn fun s _ => (hγ s).1.le
  have hoff : ∀ y ∈ range (fun s => zipMap a t (γ s)), 0 < y.im ∧ y ∉ a'.η '' Icc 0 t' := by
    rintro _ ⟨s, rfl⟩
    refine ⟨P.up (hγ s).1, hD _ (hγ s).2 (P.up (hγ s).1) fun h1 => ?_⟩
    have h2 := (g.up ⟨γ s, (hγ s).1, rfl⟩).2
    rw [← pt_zip g (hγ s).1.le] at h2
    exact h2 ((trace_eta h.reg ht).2 h1)
  have h2 := n4 z₂ i2.1.le b2
  obtain ⟨x₂, hx₂, ex₂⟩ := n3 _ (P.up i2.1) ((le_max_right _ _).trans_lt h2)
  have hR := in_range hg' h' ht' (isPreconnected_range hc) hoff hx₂ (by rw [ex₂]; exact ⟨1, by simp⟩)
  let U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hcU : ContinuousOn (zipMap a' t') U := P'.cont.mono fun z (hz : 0 < z.im) => (show (0 : ℝ) ≤ z.im from hz.le)
  have hiU : InjOn (zipMap a' t') U := P'.inj
  have hsub : ∀ s, zipMap a t (γ s) ∈ zipMap a' t' '' U := fun s => by
    obtain ⟨x, hx, e⟩ := hR _ ⟨s, rfl⟩; exact ⟨x, hx, e⟩
  let m : ℂ → ℂ := Function.invFunOn (zipMap a' t') U
  have m1 : ∀ s, 0 < (m (zipMap a t (γ s))).im ∧ zipMap a' t' (m (zipMap a t (γ s))) = zipMap a t (γ s) := fun s =>
    ⟨Function.invFunOn_mem (hsub s), Function.invFunOn_eq (hsub s)⟩
  have mc : Continuous fun s => m (zipMap a t (γ s)) := by
    rw [← continuousOn_univ]
    exact (inv_cont hU hcU hiU).comp hc.continuousOn fun s _ => hsub s
  have m0 := m1 0
  have m2 := m1 1
  simp only [Path.source, Path.target] at m0 m2
  refine ⟨m (zipMap a t z₁), m (zipMap a t z₂), n1 _ m0.1.le ?_, n2 _ m2.1.le ?_, ?_⟩
  · rw [m0.2, ← he, ← h0]
    exact n5 (show (0 : ℝ) ≤ z₁.im from i1.1.le) (by rw [dist_zero_right]; exact b1)
  · rw [m2.2]; exact (le_max_left _ _).trans_lt h2
  · refine ⟨⟨⟨fun s => m (zipMap a t (γ s)), mc⟩, by simp, by simp⟩, fun s => ⟨(m1 s).1, ?_⟩⟩
    show zipMap a' t' (m (zipMap a t (γ s))) ∈ D
    rw [(m1 s).2]; exact (hγ s).2

end IGBlueprint.Lib.N14_1FinTrcPos
