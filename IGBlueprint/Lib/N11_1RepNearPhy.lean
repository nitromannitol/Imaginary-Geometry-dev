import IGBlueprint.Lib.N11_1RepNearRai
import IGBlueprint.Lib.N11_1RepNearGat
import IGBlueprint.Lib.N11_1FinTop
import IGBlueprint.Lib.N11_1FinClose
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N11_1RepNearDcy

/-! # Node 11.1, `Near`: the difference of the means in the physical domain -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Metric InnerProductSpace
open scoped NNReal ENNReal
open QuantumZipper.CA.Koebe (koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinRail
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1FinDefs

namespace IGBlueprint.Lib.N11_1RepNear

open IGBlueprint IGBlueprint.Lib.N11_1Rep

/-- The difference of two lifts for univalent maps varies little. -/
theorem lift_two {f₁ f₂ : ℂ → ℂ} {z : ℂ} {ρ : ℝ} {κ : ℂ → ℝ} (hρ : 0 < ρ)
    (h₁ : DifferentiableOn ℂ f₁ (ball z ρ)) (i₁ : InjOn f₁ (ball z ρ))
    (h₂ : DifferentiableOn ℂ f₂ (ball z ρ)) (i₂ : InjOn f₂ (ball z ρ)) (hc : ContinuousOn κ (ball z ρ))
    (hκ : ∀ w ∈ ball z ρ, ∃ x y, IsArg x (deriv f₁ w) ∧ IsArg y (deriv f₂ w) ∧ κ w = x - y) {w : ℂ}
    (hw : ‖w - z‖ ≤ ρ / 2) : |κ w - κ z| ≤ 2 * koebeDistExp := by
  have hz : z ∈ ball z ρ := mem_ball_self hρ
  have hwb : w ∈ ball z ρ := by rw [mem_ball, dist_eq_norm]; linarith
  have key : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball z ρ) → InjOn f (ball z ρ) → ∃ A : ℂ → ℝ,
      ContinuousOn A (ball z ρ) ∧ (∀ w ∈ ball z ρ, IsArg (A w) (deriv f w)) ∧ |A w - A z| ≤ koebeDistExp := by
    intro f hf hi
    obtain ⟨L, hL, he⟩ := IGBlueprint.Lib.N29_5Fin.exists_log_convex (convex_ball z ρ) isOpen_ball ⟨z, hz⟩
      (hf.deriv isOpen_ball).continuousOn fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hf hi hw
    have hA : ∀ w ∈ ball z ρ, IsArg (L w).im (deriv f w) := fun w hw => by
      have := isArg_exp (L w); rwa [he w hw] at this
    have hAc : ContinuousOn (fun w => (L w).im) (ball z ρ) := Complex.continuous_im.comp_continuousOn hL
    refine ⟨fun w => (L w).im, hAc, hA, ?_⟩
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ball (z + t * (w - z)) (ρ / 2) ⊆ ball z ρ := fun t ht v hv => by
      rw [mem_ball, dist_eq_norm] at hv ⊢
      have e : v - z = (v - (z + t * (w - z))) + t * (w - z) := by ring
      have h3 : ‖(t : ℂ) * (w - z)‖ ≤ ρ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
      rw [e]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z + t * (w - z) ∈ ball z ρ := fun t ht =>
      hseg t ht (mem_ball_self (by positivity))
    have h1 := lift_seg (U := ball z ρ) (c := z) (v := w - z) (r := ρ / 2) (a := fun w => (L w).im) isOpen_ball hf hi
      (by positivity) hseg (hAc.comp (by fun_prop) hmem) fun t ht => hA _ (hmem t ht)
    rw [add_sub_cancel] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hw koebeDistExp_pos.le
  obtain ⟨A₁, c1, a1, b1⟩ := key h₁ i₁
  obtain ⟨A₂, c2, a2, b2⟩ := key h₂ i₂
  have h3 := int_const (convex_ball z ρ).isPreconnected (u := fun w => κ w - (A₁ w - A₂ w)) (hc.sub (c1.sub c2))
    (fun v hv => by
      obtain ⟨x, y, hx, hy, e⟩ := hκ v hv
      obtain ⟨p, hp⟩ := hx.int (a1 v hv)
      obtain ⟨q, hq⟩ := hy.int (a2 v hv)
      refine ⟨p - q, ?_⟩
      push_cast
      rw [e]; linarith) hwb hz
  have h4 : κ w - κ z = (A₁ w - A₁ z) - (A₂ w - A₂ z) := by
    have h5 : κ w - (A₁ w - A₂ w) = κ z - (A₁ z - A₂ z) := h3
    linarith
  rw [h4]
  exact (abs_sub _ _).trans (by linarith)

variable {n : ℕ} {P P' : Partition n} {N : ℕ} {B δ k R : ℝ} {e e' : Curve} {K K' : Measure HField} {m m' : ℂ → ℝ}

/-- Points in the open band. -/
theorem band_int (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ≠ 0)
    (hl : |lv (Real.log ‖gf P i rCenter‖) z| < R) : pt z ∈ interior (P.nearby R) := by
  set l := Real.log ‖gf P i rCenter‖ with hl'
  have hc : ∀ w : ℂ, w ≠ 0 → ContinuousAt (fun w : ℂ => |lv l w|) w := fun w hw =>
    (((Real.continuousAt_log (norm_ne_zero_iff.2 hw)).comp continuous_norm.continuousAt).sub continuousAt_const).abs
  have ho : IsOpen {w : ℂ | w ≠ 0 ∧ |lv l w| < R} := isOpen_iff_mem_nhds.2 fun w hw =>
    inter_mem (isOpen_ne.mem_nhds hw.1) ((hc w hw.1).eventually (gt_mem_nhds hw.2))
  refine mem_interior.2 ⟨pt '' {w : ℂ | w ≠ 0 ∧ |lv l w| < R}, ?_, pt_open.isOpenMap _ ho, ⟨z, ⟨hz, hl⟩, rfl⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (mem_nearby h hw.1).2 ⟨i, hw.2.le⟩

/-- The points of the window. -/
def Wd (P : Partition n) (Z : Region) (e : Curve) : Set ℂ := wn P Z \ pt ⁻¹' (e.map P.core).trace

theorem nc_Wd (h : P.valid N B δ) {Z : Region} {z : ℂ} (hz : z ∈ Qd P e) (hZ : pt z ∈ interior Z) :
    nc P.d z ∈ Wd P Z e := by
  obtain ⟨w, hw, rfl⟩ := hz
  rw [nc_fc h.1 hw.1]
  refine ⟨⟨hw.1, mem_preimage.2 ?_⟩, hw.2⟩
  rw [Function.comp_apply, (fc_pt h.1 hw.1).1]; exact hZ

theorem fc_Wd (h : P.valid N B δ) {Z : Region} {w : ℂ} (hw : w ∈ Wd P Z e) :
    fc P.d w ∈ Qd P e ∧ pt (fc P.d w) ∈ interior Z :=
  ⟨⟨w, ⟨hw.1.1, hw.2⟩, rfl⟩, by have := hw.1.2; rwa [mem_preimage, Function.comp_apply, (fc_pt h.1 hw.1.1).1] at this⟩

/-- The change of the charts is the identity in the physical domain. -/
theorem fc_tr (h : P.valid N B δ) (h' : P'.valid N B δ) {Z : Region} (hr : P.d.region ∩ Z = P'.d.region ∩ Z)
    {w : ℂ} (hw : w ∈ wn P Z) : tr P P' w ∈ H ∧ fc P'.d (tr P P' w) = fc P.d w := by
  have h1 : P.d.f (pt w) ∈ P'.d.region :=
    (hr.subset ⟨mem_image_of_mem _ (mem_image_of_mem _ hw.1), interior_subset hw.2⟩).1
  obtain ⟨a, b⟩ := tr_spec h' h1
  refine ⟨a, pt_inj ?_⟩
  rw [← (fc_pt h'.1 a).1, b, (fc_pt h.1 hw.1).1]

theorem Qd_swap (h : P.valid N B δ) (h' : P'.valid N B δ) {Z : Region} (hr : P.d.region ∩ Z = P'.d.region ∩ Z)
    (hb : BijOn (tr P P') (Wd P Z e) (Wd P' Z e')) {z : ℂ} (hZ : pt z ∈ interior Z) :
    (z ∈ Qd P e → z ∈ Qd P' e' ∧ nc P'.d z = tr P P' (nc P.d z)) ∧ (z ∈ Qd P' e' → z ∈ Qd P e) := by
  constructor
  · intro hz
    have h1 := nc_Wd h hz hZ
    have h2 := hb.mapsTo h1
    have h3 := fc_tr h h' hr h1.1
    rw [fc_nc (Qd_dm e hz)] at h3
    refine ⟨h3.2 ▸ (fc_Wd h' h2).1, ?_⟩
    have h4 := nc_fc h'.1 h3.1
    rwa [h3.2] at h4
  · intro hz
    obtain ⟨w, hw, he⟩ := hb.surjOn (nc_Wd h' hz hZ)
    have h3 := fc_tr h h' hr hw.1
    rw [he, fc_nc (Qd_dm e' hz)] at h3
    exact h3.2 ▸ (fc_Wd h hw).1

theorem Qd_off (h : P.valid N B δ) {z : ℂ} (hz : z ∈ Qd P e) : nc P.d z ∈ off (e.map P.core) := by
  obtain ⟨w, hw, rfl⟩ := hz
  rwa [nc_fc h.1 hw.1]

/-- The components of the physical domain off the record are simply connected. -/
theorem Qd_comp (h : P.valid N B δ) (hL : Law k P e K m) {z : ℂ} (hz : z ∈ Qd P e) : ∃ Φ : ℂ → ℂ,
    DifferentiableOn ℂ Φ H ∧ InjOn Φ H ∧ Φ '' H = connectedComponentIn (Qd P e) z := by
  obtain ⟨st, T, -, -, hc, hm, -⟩ := hL.run
  have hw := Qd_off h hz
  have hwz : fc P.d (nc P.d z) = z := fc_nc (Qd_dm e hz)
  have hnd : DifferentiableOn ℂ (nc P.d) (Qd P e) := (inv_diff QuantumZipper.isOpen_H (fc_diff h.1) (fc_inj h.1)).mono
    (Qd_dm e)
  have hS := isOpen_ofc (e.map P.core)
  have hSd : DifferentiableOn ℂ (fc P.d) (off (e.map P.core)) := (fc_diff h.1).mono (off_H _)
  unfold Qd at hz hnd ⊢
  rw [hc] at hw hz hnd hS hSd ⊢
  set S := off (N11_1FinCur.cutE st T)
  obtain ⟨Y, b, l, Bad, g, hs⟩ := hm.side _ hw
  set O := connectedComponentIn S (nc P.d z) with hO
  have hOS : O ⊆ S := connectedComponentIn_subset _ _
  have hOo : IsOpen O := hS.connectedComponentIn
  have himg : fc P.d '' O = connectedComponentIn (fc P.d '' S) z := by
    refine Subset.antisymm ?_ ?_
    · refine (isPreconnected_connectedComponentIn.image _ (hSd.continuousOn.mono hOS)).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn hw, hwz⟩ (image_mono hOS)
    · have h1 : nc P.d '' connectedComponentIn (fc P.d '' S) z ⊆ O := by
        refine (isPreconnected_connectedComponentIn.image _ (hnd.continuousOn.mono
          (by have := connectedComponentIn_subset (fc P.d '' S) z; exact this))).subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hz)) ?_
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset _ _ hv
        rwa [nc_fc h.1 hu.1]
      intro v hv
      refine ⟨nc P.d v, h1 (mem_image_of_mem _ hv), ?_⟩
      obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset _ _ hv
      rw [nc_fc h.1 hu.1]
  have hinv := inv_diff hOo hs.diff hs.bij.injOn
  rw [hs.bij.image_eq] at hinv
  have hmem : ∀ v ∈ H, Function.invFunOn Y O v ∈ O := fun v hv =>
    Function.invFunOn_mem (by have := hs.bij.surjOn hv; exact this)
  have heq : ∀ v ∈ H, Y (Function.invFunOn Y O v) = v := fun v hv =>
    Function.invFunOn_eq (by have := hs.bij.surjOn hv; exact this)
  refine ⟨fc P.d ∘ Function.invFunOn Y O, hSd.comp hinv fun v hv => hOS (hmem v hv), fun u hu v hv e => ?_, ?_⟩
  · have h1 := (fc_inj h.1) (hOS (hmem u hu)).1 (hOS (hmem v hv)).1 e
    rw [← heq u hu, h1, heq v hv]
  · rw [image_comp, ← himg]
    congr 1
    refine Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact hmem v hv) fun u hu => ⟨Y u, hs.bij.mapsTo hu, ?_⟩
    exact hs.bij.injOn (hmem _ (hs.bij.mapsTo hu)) hu (heq _ (hs.bij.mapsTo hu))

end IGBlueprint.Lib.N11_1RepNear
