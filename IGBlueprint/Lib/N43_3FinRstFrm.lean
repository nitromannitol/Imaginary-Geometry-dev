import IGBlueprint.Lib.N43_3FinRstSec
import IGBlueprint.Lib.N29_8FinPos
import IGBlueprint.Lib.N27_1FinBkD

/-!
# Node 43.3, the restart: the slit chart in the logarithmic cover of the ray

`F` maps the half-plane into the complement of the past up to `q` of a plane ray `e`, seen from `z`. On an interval which `F`
sends to this past, the chart is read in the cover (`Frm`): `F y = z + exp (Psi (ζ y))`, with increasing boundary values `Z`.
`exists_sides`: if the interval contains the seed and does not reach the tip, then its right part lies on the left bank and its
left part on the right bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge exists_edge exists_zeta zeta_im pt_cl)
open IGBlueprint.Lib.N27_1Fin (Lb Rb)
local notation "QH" => QuantumZipper.H

variable {F gL ζ : ℂ → ℂ} {Z : ℝ → ℝ} {z : ℂ} {e : PlaneRay} {q a b s : ℝ}

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem log_holo {ℓ u : ℂ → ℂ} (hl : ContinuousOn ℓ QH) (hu : DifferentiableOn ℂ u QH) (he : ∀ y ∈ QH, cexp (ℓ y) = u y) :
    DifferentiableOn ℂ ℓ QH := by
  intro y hy
  have h1 : DifferentiableAt ℂ u y := hu.differentiableAt (H_open.mem_nhds hy)
  have h3 : HasStrictDerivAt cexp (cexp (ℓ y)) (ℓ y) := Complex.hasStrictDerivAt_exp _
  have h4 := h3.to_localInverse (Complex.exp_ne_zero _)
  have h5 : (h3.localInverse _ _ _ (Complex.exp_ne_zero _)) ∘ u =ᶠ[𝓝 y] ℓ := by
    have h6 := h3.eventually_left_inverse (Complex.exp_ne_zero _)
    have h7 := (hl.continuousAt (H_open.mem_nhds hy)).eventually h6
    filter_upwards [h7, H_open.mem_nhds hy] with v hv hvH
    show h3.localInverse _ _ _ _ (u v) = _
    rw [← he v hvH]; exact hv
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ h5.symm).differentiableWithinAt
  refine DifferentiableAt.comp y ?_ h1
  rw [← he y hy]
  exact h4.hasDerivAt.differentiableAt

/-- The image of the half-plane lies in the exterior of the past. -/
theorem maps_ext (hF : NearId F) {K : Set ℂ} (hm : ∀ y ∈ QH, F y - z ∉ K) : ∀ y ∈ QH, F y - z ∈ pt ⁻¹' unboundedComp K := by
  set G : Set ℂ := (fun y => F y - z) '' QH with hG
  have hGc : IsPreconnected (pt '' G) :=
    (N29_7Fin.convex_H.isPreconnected.image _ (hF.diff.continuousOn.sub continuousOn_const)).image _
      OnePoint.continuous_coe.continuousOn
  have hcl : pole ∈ closure (pt '' G) := by
    obtain ⟨C, hC, hn⟩ := hF.near
    have h1 : Tendsto (fun T : ℝ => pt (F ((T : ℂ) * I) - z)) atTop (𝓝 pole) := by
      refine (OnePoint.tendsto_coe_infty (X := ℂ)).comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(C + ‖z‖)) tendsto_id)
      filter_upwards [eventually_gt_atTop 0] with T hT
      obtain ⟨hTm, -⟩ := high_mem hT
      have h2 := hn _ (le_of_lt (show 0 < ((T : ℂ) * I).im from hTm))
      have h3 : ‖(T : ℂ) * I‖ = T := by simp [abs_of_pos hT]
      have h4 : (T : ℂ) * I = (F (T * I) - z) - (F (T * I) - T * I) + z := by ring
      have h5 : T ≤ ‖F (T * I) - z‖ + ‖F (T * I) - T * I‖ + ‖z‖ := by
        rw [← h3]
        conv_lhs => rw [h4]
        rw [h3]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      show T + -(C + ‖z‖) ≤ _
      linarith
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [eventually_gt_atTop 0] with T hT using ⟨_, ⟨_, (high_mem hT).1, rfl⟩, rfl⟩
  have h1 : IsPreconnected (insert pole (pt '' G)) :=
    hGc.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have h2 : insert pole (pt '' G) ⊆ (pt '' K)ᶜ := by
    refine insert_subset ?_ ?_
    · rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨w, hw, he⟩
      rw [OnePoint.coe_injective he] at hw
      exact hm y hy hw
  intro y hy
  exact h1.subset_connectedComponentIn (mem_insert _ _) h2 (mem_insert_of_mem _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩)

/-- The slit chart read in the cover of the past up to `q`, on the interval `(a, b)`. -/
structure Frm (F : ℂ → ℂ) (z : ℂ) (e : PlaneRay) (q a b : ℝ) (gL ζ : ℂ → ℂ) (Z : ℝ → ℝ) : Prop where
  gd : DifferentiableOn ℂ gL QH
  ge : ∀ y ∈ QH, cexp (gL y) = F y - z
  zd : DifferentiableOn ℂ ζ QH
  zm : MapsTo ζ QH QH
  zi : InjOn ζ QH
  eq : ∀ y ∈ QH, Psi e q (ζ y) = gL y
  edge : Edge ζ a b Z
  val : ∀ t ∈ Ioo a b, e.inv q (pt (cexp (I * (Z t : ℂ)))) = pt (F t - z)

theorem exists_frm (hF : NearId F) (he : Fine e) (hm : ∀ y ∈ QH, F y - z ∉ e.trace q)
    (hv : ∀ t ∈ Ioo a b, F t - z ∈ e.trace q) : ∃ gL ζ Z, Frm F z e q a b gL ζ Z := by
  have hx := maps_ext hF hm
  have h0 : ∀ y ∈ QH, F y - z ≠ 0 := fun y hy h => hm y hy (by rw [h]; exact zero_mem_trace e q)
  have hd : DifferentiableOn ℂ (fun y => F y - z) QH := hF.diff.sub_const z
  obtain ⟨gL, hg, hge⟩ := N29_5Fin.exists_log_convex N29_7Fin.convex_H H_open N29_7Fin.H_nonempty hd.continuousOn h0
  have hgi : InjOn gL QH := fun u hu v hv h => hF.inj hu hv (by
    have h1 := hge u hu; rw [h, hge v hv] at h1; exact (sub_left_injective h1).symm)
  obtain ⟨ζ, zd, zm, zi, hz⟩ := exists_zeta he.gen q (log_holo hg hd hge) hgi fun y hy => by
    rw [hge y hy]; exact hx y hy
  have hlim : ∀ x : ℝ, Tendsto (fun y => F y - z) (𝓝[QH] (x : ℂ)) (𝓝 (F x - z)) := fun x =>
    ((hF.cont x (by simp)).mono_left (nhdsWithin_mono _ fun w (hw : 0 < w.im) => le_of_lt hw)).sub_const z
  obtain ⟨Z, hZ⟩ := exists_edge zd zm zi (a := a) (b := b) fun x hx =>
    zeta_im he.gen q zm hz inf_le_right (hv x hx) ((hlim x).congr' (by
      filter_upwards [self_mem_nhdsWithin] with y hy using (hge y hy).symm))
  refine ⟨gL, ζ, Z, log_holo hg hd hge, hge, zd, zm, zi, hz, hZ, fun t ht => ?_⟩
  have hnb : (𝓝[QH] (t : ℂ)).NeBot := nhds_H_neBot (y := (t : ℂ)) (by simp)
  have h1 : Tendsto (fun y => e.inv q (pt (cexp (I * ζ y)))) (𝓝[QH] (t : ℂ)) (𝓝 (e.inv q (pt (cexp (I * (Z t : ℂ)))))) := by
    have h2 := ((gen_disk he.gen q).1.2 (pt (cexp (I * (Z t : ℂ)))) (pt_cl (exp_mem_cl (by simp)))).tendsto
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (OnePoint.continuous_coe.tendsto _).comp
        ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _ |>.comp (hZ.lim t ht))
    · filter_upwards [self_mem_nhdsWithin] with y hy using subset_closure ⟨_, exp_mem_D (zm hy), rfl⟩
  refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ ((OnePoint.continuous_coe.tendsto _).comp (hlim t)))
  filter_upwards [self_mem_nhdsWithin] with y hy
  show pt (F y - z) = _
  rw [inv_exp he.gen (vis_of_pos he.gen q (zm hy)), hz y hy, hge y hy]

/-- Another sheet. -/
theorem Frm.shift (h : Frm F z e q a b gL ζ Z) (k : ℤ) :
    Frm F z e q a b (fun y => gL y - 2 * π * k * I) (fun y => ζ y + 2 * π * k) (fun t => Z t + 2 * π * k) := by
  have him : ∀ w : ℂ, (w + 2 * π * k).im = w.im := fun w => by simp
  have hball : ∀ (w : ℂ) (c : ℝ) (r : ℝ), w ∈ ball (((c + 2 * π * k : ℝ)) : ℂ) r ↔ w - 2 * π * k ∈ ball (c : ℂ) r := fun w c r => by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm]
    push_cast
    rw [show w - (↑c + 2 * ↑π * ↑k) = w - 2 * ↑π * ↑k - ↑c by ring]
  refine ⟨h.gd.sub_const _, fun y hy => ?_, h.zd.add_const _, fun y hy => ?_, fun u hu v hv huv => h.zi hu hv (add_left_injective _ huv),
    fun y hy => by simp only [Psi_period, h.eq y hy], ⟨fun x hx => ?_, h.edge.cont.add continuousOn_const, fun x hx y hy hxy => ?_, fun x hx ε hε => ?_, fun x hx => ?_⟩,
    fun t ht => ?_⟩
  · rw [Complex.exp_sub, h.ge y hy, show (2 * π * k * I : ℂ) = k * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I, div_one]
  · show 0 < (ζ y + 2 * π * k).im
    rw [him]; exact h.zm hy
  · have := (h.edge.lim x hx).add_const (2 * π * k : ℂ)
    convert this using 2
    push_cast; ring
  · exact add_lt_add_left (h.edge.mono hx hy hxy) _
  · obtain ⟨δ, hδ, h1⟩ := h.edge.onto x hx ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    obtain ⟨y, hy, h2⟩ := h1 (w - 2 * π * k) ⟨by
      show 0 < (w - 2 * π * k).im
      have h3 := him (w - 2 * π * k)
      rw [sub_add_cancel] at h3
      rw [← h3]; exact hw.1, (hball _ _ _).1 hw.2⟩
    exact ⟨y, hy, by simp only [h2]; ring⟩
  · obtain ⟨c, hc, h1⟩ := h.edge.slope x hx
    refine ⟨c, hc, h1.congr fun p => ?_⟩
    by_cases hp : p.2 = p.1
    · rw [hp, dslope_same, dslope_same, deriv_add_const]
    · rw [dslope_of_ne _ hp, dslope_of_ne _ hp, slope_def_field, slope_def_field, add_sub_add_right_eq_sub]
  · have h1 : cexp (I * ((Z t + 2 * π * k : ℝ) : ℂ)) = cexp (I * (Z t : ℂ)) := by
      rw [← exp_period (Z t : ℂ) k]; push_cast; rfl
    rw [h1]; exact h.val t ht

/-- The value at a visible point. -/
theorem Frm.value (h : Frm F z e q a b gL ζ Z) (he : Fine e) {t : ℝ} (ht : t ∈ Ioo a b) (hv : Vis e q (Z t : ℂ)) :
    F t - z = cexp (Psi e q (Z t : ℂ)) := by
  have h1 := h.val t ht
  rw [inv_exp he.gen hv] at h1
  exact (OnePoint.coe_injective h1).symm

/-- A boundary point of the seed is the first access. -/
theorem start_angle (he : Fine e) {y : ℝ} (hv : ¬ Vis e q (y : ℂ)) : ∃ k : ℤ, y + 2 * π * k + e.U q = -e.X q := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set m := toIcoDiv hpi (-e.X q) (y + e.U q) with hm
  have h1 := sub_toIcoDiv_zsmul_mem_Ico hpi (-e.X q) (y + e.U q)
  rw [← hm, zsmul_eq_mul] at h1
  refine ⟨-m, ?_⟩
  set y' : ℝ := y + 2 * π * ((-m : ℤ) : ℝ) with hy'
  have e1 : y' + e.U q = y + e.U q - m * (2 * π) := by rw [hy']; push_cast; ring
  rw [← e1] at h1
  have hnv : ¬ Vis e q (y' : ℂ) := fun h => hv (by
    have h2 := vis_period h m
    convert h2 using 1
    rw [hy']; push_cast; ring)
  obtain ⟨T, hT, -⟩ := N27_1Fin.exists_times he q
  rcases h1.1.lt_or_eq with h2 | h2
  · exfalso
    rcases lt_trichotomy (y' + e.U q) 0 with h3 | h3 | h3
    · exact hnv (hT y' (Or.inr ⟨h2, h3⟩)).1
    · refine hnv ?_
      have := vis_tip he.gen he.ne q
      rwa [show -e.U q = y' by linarith] at this
    · exact hnv (hT y' (Or.inl ⟨h3, by linarith [h1.2]⟩)).1
  · exact h2.symm

/-- **The banks at the seed.** -/
theorem exists_sides (hF : NearId F) (he : Fine e) (hm : ∀ y ∈ QH, F y - z ∉ e.trace q) (hs : s ∈ Ioo a b) (hFs : F s = z)
    (hin : ∀ t < q, e.η t ≠ e.η q) (hv : ∀ t ∈ Ioo a b, F t - z = 0 ∨ ∃ r < q, F t - z = e.η r) :
    ∃ gL ζ Z, Frm F z e q a b gL ζ Z ∧ (∀ t ∈ Ioo s b, Z t ∈ Lb e q) ∧ ∀ t ∈ Ioo a s, Z t + 2 * π ∈ Rb e q := by
  obtain ⟨g₀, ζ₀, Z₀, h⟩ := exists_frm hF he hm (a := a) (b := b) fun t ht => by
    rcases hv t ht with h | ⟨r, hr, h⟩
    · rw [h]; exact zero_mem_trace e q
    · rw [h]; exact mem_insert_of_mem _ ⟨r, hr.le, rfl⟩
  have hns : ¬ Vis e q (Z₀ s : ℂ) := fun hvs => by
    have h1 := h.value he hs hvs
    rw [hFs, sub_self] at h1
    exact Complex.exp_ne_zero _ h1.symm
  obtain ⟨k, hk⟩ := start_angle he hns
  have h' := h.shift k
  set Z : ℝ → ℝ := fun t => Z₀ t + 2 * π * k with hZ
  have hZs : Z s + e.U q = -e.X q := hk
  refine ⟨_, _, Z, h', ?_, ?_⟩
  -- the tip is not met
  all_goals
    have hno : ∀ t ∈ Ioo a b, ∀ j : ℤ, Z t + 2 * π * j ≠ -e.U q := fun t ht j hj => by
      have h1 := vis_tip he.gen he.ne q
      have hvt : Vis e q (Z t : ℂ) := by
        have h2 := vis_period h1 (-j)
        convert h2 using 1
        rw [← hj]; push_cast; ring
      have h3 := h'.value he ht hvt
      have h4 : cexp (Psi e q (Z t : ℂ)) = e.η q := by
        rw [← he.exp q, ← Psi_tip e q]
        have h5 : ((-e.U q : ℝ) : ℂ) = (Z t : ℂ) + 2 * π * j := by rw [← hj]; push_cast; ring
        rw [h5, Psi_period, Complex.exp_sub, show (2 * π * j * I : ℂ) = j * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I, div_one]
      rw [h4] at h3
      rcases hv t ht with h6 | ⟨r, hr, h6⟩
      · exact he.ne q (h3.symm.trans h6)
      · exact hin r hr (h6.symm.trans h3)
  · intro t ht
    have ht' : t ∈ Ioo a b := ⟨hs.1.trans ht.1, ht.2⟩
    have h1 : Z s < Z t := h'.edge.mono hs ht' ht.1
    refine ⟨by linarith, ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hc : ContinuousOn Z (Icc s t) := h'.edge.cont.mono fun x hx => ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
    have hX := (N29_6Fin.X_mem he.gen q).1
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc ht.1.le hc (show -e.U q ∈ Icc (Z s) (Z t) from ⟨by linarith, by linarith⟩)
    exact hno x ⟨hs.1.trans_le hx.1, hx.2.trans_lt ht.2⟩ 0 (by simpa using hxe)
  · intro t ht
    have ht' : t ∈ Ioo a b := ⟨ht.1, ht.2.trans hs.2⟩
    have h1 : Z t < Z s := h'.edge.mono ht' hs ht.2
    refine ⟨?_, by show Z t + 2 * π + e.U q < 2 * π - e.X q; linarith⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hc : ContinuousOn Z (Icc t s) := h'.edge.cont.mono fun x hx => ⟨ht.1.trans_le hx.1, hx.2.trans_lt hs.2⟩
    have hX := (N29_6Fin.X_mem he.gen q).2
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc ht.2.le hc (show -e.U q - 2 * π ∈ Icc (Z t) (Z s) from ⟨by linarith, by linarith⟩)
    exact hno x ⟨ht.1.trans_le hx.1, hx.2.trans_lt hs.2⟩ 1 (by rw [hxe]; push_cast; ring)

end IGBlueprint.Lib.N43_3Fin.Rst
