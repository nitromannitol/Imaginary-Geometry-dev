import IGBlueprint.Lib.N72_7FinFldTop
import IGBlueprint.Lib.N72_7FinFlkDefs
import IGBlueprint.Lib.N72_0FinBan
import IGBlueprint.Lib.N49_3FinSpl

/-!
# Node 72.7, `DenseStep`: from the band to `Thru`

`thru_of`: if the lift of the path up to `v` has a band and a point of the circle is free at the time `v`, then `Thru r v`. The lifted domain, a small ball about the free
point and the lower half-plane are together connected and miss the path, so the lifted domain is off the closed band (`off_band`); then `core`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fld

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC lc wp wp_cont wp_inj wp_zero Kap exists_kap rim_of)
open IGBlueprint.Lib.N72_3Fin (LiftAt)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_7Fin.Flk (Free Thru)

variable {r : Radial} {v : ℝ≥0} {X : Curve} {W : BankPair}

/-- A point of the cover, in turns, on the sphere. -/
def F (w : ℂ) : Sph := wp (2 * π * w)

/-- Its point in the disc. -/
def Ph (r : Radial) (w : ℂ) : ℂ := cis (r.W 0) * Complex.exp (2 * π * Complex.I * w)

theorem F_cont : Continuous F := wp_cont.comp (continuous_const.mul continuous_id)

theorem F_inj : Function.Injective F := fun _ _ h => mul_left_cancel₀ N72_3Fin.Lap.two_pi_ne (wp_inj h)

theorem F_open {O : Set ℂ} (hO : IsOpen O) : IsOpen (F '' O) := by
  have h1 : IsOpen ((fun w : ℂ => 2 * π * w) '' O) := (Homeomorph.mulLeft₀ _ N72_3Fin.Lap.two_pi_ne).isOpenMap O hO
  have e : F '' O = exchange ⁻¹' (pt '' ((fun w : ℂ => 2 * π * w) '' O)) := by
    ext x; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, (N3_2.exchange_exchange _).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
      refine ⟨w, hw, ?_⟩
      show exchange (pt _) = x
      rw [e, N3_2.exchange_exchange]
  rw [e]
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ h1).preimage N17_2Rev.continuous_exchange

theorem F_closure {G : Set ℂ} (hb : Bornology.IsBounded G) : closure (F '' G) ⊆ F '' closure G :=
  closure_minimal (image_mono subset_closure) (hb.isCompact_closure.image F_cont).isClosed

theorem F_cv (r : Radial) (t : ℝ≥0) : F (cv r t) = wp (lc r t) := by
  unfold F cv lc
  congr 1
  have := N72_3Fin.Lap.two_pi_ne
  unfold fullTurn; push_cast; field_simp

theorem Ph_cv (hA : AllGen r.W) (t : ℝ≥0) : Ph r (cv r t) = r.tip t := by
  show _ = radialTip r.W t
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t)]
  unfold Ph cis cv
  rw [← Complex.exp_add]; congr 1
  have := N72_3Fin.Lap.two_pi_ne
  unfold fullTurn; push_cast; field_simp; ring

theorem Ph_real (r : Radial) (x : ℝ) : Ph r x = cis (r.W 0 + 2 * π * x) := by
  unfold Ph cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cv_nonneg (hA : AllGen r.W) (t : ℝ≥0) : 0 ≤ (cv r t).im := by
  unfold cv
  rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have h := N23_1Fin.radialCoverTip_im_nonneg' hA 0 t
  rw [N23_1Fin.shiftW_zero] at h
  exact div_nonneg h (by unfold fullTurn; positivity)

theorem Ph_cont (r : Radial) : Continuous (Ph r) := by unfold Ph; fun_prop

theorem Ph_open (r : Radial) {O : Set ℂ} (hO : IsOpen O) : IsOpen (Ph r '' O) := by
  have h1 : IsOpen ((fun w : ℂ => 2 * π * Complex.I * w) '' O) :=
    (Homeomorph.mulLeft₀ _ (mul_ne_zero N72_3Fin.Lap.two_pi_ne Complex.I_ne_zero)).isOpenMap O hO
  have h2 := (Homeomorph.mulLeft₀ _ (show cis (r.W 0) ≠ 0 from Complex.exp_ne_zero _)).isOpenMap _ (Complex.isOpenMap_exp _ h1)
  rwa [image_image, image_image] at h2

/-- **The path of the lift.** -/
theorem lift_trace (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hX : LiftAt r v X) :
    X.trace = (fun s => F (cv r s)) '' Iic v ∧ X.start = F 0 ∧ X.finish = F (cv r v) := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  have e := N72_0Fin.Ban.part_of_lift hw hA h0 k hX
  have hv : κ v ∈ Icc (0 : ℝ) 1 := ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, (k.lt v).le⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [e, N49_3Fin.trace_part _ hv]
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨s, rfl⟩ := k.surj u ⟨hu.1, hu.2.trans_lt (k.lt v)⟩
      exact ⟨s, k.mono.le_iff_le.1 hu.2, (F_cv r s).trans (k.run s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨κ s, ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, k.mono.monotone hs⟩, (k.run s).trans (F_cv r s).symm⟩
  · rw [hX.start]; unfold F; rw [mul_zero, wp_zero]
  · rw [e, F_cv, ← k.run]
    show (Curve.part _ 0 (κ v)).run 1 = _
    rw [N48_3Fin.part_run _ hv ⟨zero_le_one, le_rfl⟩, mul_one]

/-- The lifted domain is connected. -/
theorem lift_conn (hA : AllGen r.W) (v : ℝ≥0) : IsPreconnected {w : ℂ | Ph r w ∈ r.dom v} := by
  have h1 : IsPreconnected {z : ℂ | Complex.exp (Complex.I * z) ∈ radialDomain r.W v} := by
    rw [← (N72_3Fin.Lap.em_bij (T := v) hA).image_eq]
    exact N72_3Fin.Lap.Wl.H_pre.image _ (N72_3Fin.Lap.em_diff hA).continuousOn
  have h2 := h1.image (fun z : ℂ => (z - r.W 0) / (2 * π)) (by fun_prop)
  have hp := N72_3Fin.Lap.two_pi_ne
  have key : ∀ w : ℂ, Ph r w = Complex.exp (Complex.I * (r.W 0 + 2 * π * w)) := fun w => by
    unfold Ph cis; rw [← Complex.exp_add]; congr 1; ring
  convert h2 using 1
  ext w; constructor
  · intro hw
    refine ⟨r.W 0 + 2 * π * w, ?_, ?_⟩
    · show _ ∈ radialDomain r.W v; rw [← key]; exact hw
    · show (r.W 0 + 2 * π * w - r.W 0 : ℂ) / (2 * π) = w
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hp]
  · rintro ⟨z, hz, rfl⟩
    show Ph r _ ∈ radialDomain r.W v
    rw [key, mul_div_cancel₀ _ hp, add_sub_cancel]; exact hz

/-- **The lifted domain is off the band** when a point of the circle is free. -/
theorem off_band (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hX : LiftAt r v X) (hE : W.encloses X) {φ : ℝ} (hφ : Free r v φ) {w : ℂ}
    (hwd : Ph r w ∈ r.dom v) : F w ∉ W.closed := by
  obtain ⟨tX, -, -⟩ := lift_trace hw hA h0 hX
  set P : Set ℂ := cv r '' Iic v with hP
  have htr : ∀ s ≤ v, r.tip s ∈ r.trace v := fun s hs => ⟨s, ⟨bot_le, hs⟩, rfl⟩
  have hPc : IsClosed P := by
    have h1 : Continuous (cv r) := ((N23_1Fin.continuous_coverTip hA).sub continuous_const).div_const _
    have h2 : IsCompact (Iic v) := by rw [← Icc_bot]; exact isCompact_Icc
    exact (h2.image h1).isClosed
  have hφP : (φ : ℂ) ∉ P := by
    rintro ⟨s, hs, e⟩
    refine hφ.2 ?_
    rw [← Ph_real, ← e, Ph_cv hA]; exact htr s hs
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hPc.isOpen_compl _ hφP
  have hdP : ∀ w, Ph r w ∈ r.dom v → w ∉ P := by
    rintro _ h ⟨s, hs, rfl⟩
    rw [Ph_cv hA] at h
    have h1 : r.dom v = connectedComponentIn (D \ radialTip r.W '' Icc 0 v) 0 := (hA.gen0 v).2.2.2.2.2
    rw [h1] at h
    exact (connectedComponentIn_subset _ _ h).2 (htr s hs)
  have hlP : ∀ w : ℂ, w.im < 0 → w ∉ P := by
    rintro _ h ⟨s, -, rfl⟩; exact absurd h (not_lt.2 (cv_nonneg hA s))
  set L : Set ℂ := {w | w.im < 0} with hL
  set B : Set ℂ := Metric.ball (φ : ℂ) ε with hB
  set O : Set ℂ := {w | Ph r w ∈ r.dom v} with hO
  have hLB : (L ∩ B).Nonempty := by
    refine ⟨φ - ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show (φ - ((ε / 2 : ℝ) : ℂ) * Complex.I : ℂ).im < 0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]; linarith
    · rw [hB, Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hBO : (B ∩ O).Nonempty := by
    obtain ⟨_, ⟨w, hw, rfl⟩, hwd⟩ := mem_closure_iff.1 hφ.1 _ (Ph_open r Metric.isOpen_ball) ⟨φ, Metric.mem_ball_self hε, Ph_real r φ⟩
    exact ⟨w, hw, hwd⟩
  have hLc : IsPreconnected L := (convex_halfSpace_im_lt 0).isPreconnected
  have hLB' : IsPreconnected (L ∪ B) := by
    obtain ⟨x, h1, h2⟩ := hLB
    exact hLc.union x h1 h2 (convex_ball _ _).isPreconnected
  have hall : IsPreconnected (L ∪ B ∪ O) := by
    obtain ⟨x, h1, h2⟩ := hBO
    exact hLB'.union x (Or.inr h1) h2 (lift_conn hA v)
  have hoff : ∀ x ∈ L ∪ B ∪ O, x ∉ P := by
    rintro x ((h | h) | h); exacts [hlP x h, hb h, hdP x h]
  have hn : F (-Complex.I / (2 * π)) = north (-1) := by
    unfold F; rw [mul_div_cancel₀ _ N72_3Fin.Lap.two_pi_ne]; exact N72_3Fin.Lap.dn_north
  have hnL : -Complex.I / (2 * π) ∈ L := by
    show (-Complex.I / (2 * π) : ℂ).im < 0
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im, Complex.neg_im, Complex.I_im]
    exact div_neg_of_neg_of_pos (by norm_num) Real.two_pi_pos
  intro hin
  rw [hE.2.1] at hin
  refine hin ((hall.image F F_cont.continuousOn).subset_connectedComponentIn ⟨_, Or.inl (Or.inl hnL), hn⟩ ?_ ⟨w, Or.inr hwd, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩ hxt
  rw [tX] at hxt
  obtain ⟨s, hs, e⟩ := hxt
  exact hoff x hx ⟨s, hs, F_inj e⟩

/-- **A band has no dead end**, for the lifted path. -/
theorem thru_of (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hX : LiftAt r v X) (hE : W.encloses X) {φ : ℝ} (hφ : Free r v φ) : Thru r v := by
  intro G z hG hGb hf h0G h1G s hs hsG
  obtain ⟨tX, sX, fX⟩ := lift_trace hw hA h0 hX
  have hcl := F_closure hGb
  refine core (X := X) (W := W) (G := F '' G) (z := F z) hE.1 hE.2.2.2 (F_open hG) (fun x hx => ?_) ?_ ?_ (F (cv r s)) ?_ ⟨_, hsG, rfl⟩
  · rw [(F_open hG).frontier_eq] at hx
    obtain ⟨g, hg, rfl⟩ := hcl hx.1
    have hg' : g ∈ frontier G := by rw [hG.frontier_eq]; exact ⟨hg, fun h => hx.2 ⟨g, h, rfl⟩⟩
    rcases hf g hg' with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (off_band hw hA h0 hX hE hφ h)
  · rw [sX]; rintro ⟨g, hg, e⟩; exact h0G (F_inj e ▸ hg)
  · rw [fX]; rintro ⟨g, hg, e⟩; exact h1G (subset_closure (F_inj e ▸ hg))
  · rw [hE.2.1]
    intro h
    refine connectedComponentIn_subset _ _ h ?_
    rw [tX]; exact ⟨s, hs, rfl⟩

end IGBlueprint.Lib.N72_7Fin.Fld
