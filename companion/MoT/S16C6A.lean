import IGBlueprint.Lib.N72_7FinAcsMea
import IGBlueprint.Lib.N79_1Standard
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S03S2A
import MoT.S16RBA
import MoT.Anc16Def
import MoT.SrfOpen

/-!
# 16.C6a, part A: lemmas

* `Scales h`: the bank lengths of the field `h` under all dilations at once; from `LengthReadings`; kept by dilations.
* `bankPos_same`: two lists of beads which differ by dilations have the same positions on the banks.
* `exists_clock`: two length clocks differ by an increasing bijection of `[0,1]`.
* `ext_local`: two fields which agree near every point are equal. `rest_of_chart`: fields which agree in a chart agree on its image.
* `unif_dil`: a chart of the half-plane after a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical Manifold ContDiff

namespace MoT.S16C6

/-! ## Lengths under dilations -/

/-- The bank lengths of `h` follow every dilation `z ↦ a z`. -/
def Scales (γ : ℝ) (h : HField) : Prop := ∀ a : ℝ, 0 < a → ∀ s : Side,
  bankTotal γ (chg γ hWin (mulChart a) h) s = bankTotal γ h s ∧
    ∀ x : ℝ, bankLen γ (chg γ hWin (mulChart a) h) s (Ioc 0 x) = bankLen γ h s (Ioc 0 (a * x))

theorem bankLen_apply (γ : ℝ) (h : HField) (s : Side) {B : Set ℝ} (hB : MeasurableSet B) (hB0 : B ⊆ Ioi 0) :
    bankLen γ h s B = qLen γ h ((fun x => s.sign * x) ⁻¹' B) := by
  unfold bankLen
  rw [Measure.restrict_apply hB, inter_eq_left.2 hB0, Measure.map_apply (measurable_const_mul _) hB]

theorem scales_of_readings {γ : ℝ} {h : HField} (H : LengthReadings γ h) : Scales γ h := by
  intro a ha s
  have key : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 → ∀ B' : Set ℝ, MeasurableSet B' → B' ⊆ Ioi 0 → (∀ x, x ∈ B ↔ a * x ∈ B') →
      bankLen γ (chg γ hWin (mulChart a) h) s B = bankLen γ h s B' := by
    intro B hB hB0 B' hB' hB0' hBB
    have h1 := H.chart (mulChart a) (conf_mul_half ha) {0}ᶜ isOpen_compl_singleton (fun x => a * x) (fun x hx => by
      refine ⟨mul_ne_zero ha.ne' hx, ?_⟩
      have hc : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
      have h2 := (hc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
      have e : mulChart (a : ℂ) (x : ℂ) = ((a * x : ℝ) : ℂ) := by simp [mulChart]
      rwa [e] at h2) ((fun x => s.sign * x) ⁻¹' B) (fun x hx => by
        rintro rfl
        have h3 : s.sign * 0 ∈ Ioi (0 : ℝ) := hB0 hx
        simp at h3) (measurable_const_mul _ hB)
    rw [bankLen_apply γ _ s hB hB0, bankLen_apply γ _ s hB' hB0']
    refine h1.trans (congrArg _ ?_)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show s.sign * (a * x) ∈ B'
      rw [mul_left_comm]
      exact (hBB _).1 hx
    · intro hy
      refine ⟨a⁻¹ * y, ?_, mul_inv_cancel_left₀ ha.ne' y⟩
      show s.sign * (a⁻¹ * y) ∈ B
      rw [hBB, mul_left_comm, mul_inv_cancel_left₀ ha.ne']
      exact hy
  refine ⟨?_, fun x => key _ measurableSet_Ioc (fun y hy => hy.1) _ measurableSet_Ioc (fun y hy => hy.1) fun y => ?_⟩
  · have e : ∀ k : HField, bankTotal γ k s = bankLen γ k s (Ioi 0) := fun k => by
      unfold bankTotal bankLen
      rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply measurableSet_Ioi, univ_inter, inter_self]
    rw [e, e]
    exact key _ measurableSet_Ioi Subset.rfl _ measurableSet_Ioi Subset.rfl fun y => (mul_pos_iff_of_pos_left ha).symm
  · exact and_congr (mul_pos_iff_of_pos_left ha).symm (mul_le_mul_iff_right₀ ha).symm

theorem dil_dil (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : HField) :
    chg γ hWin (mulChart b) (chg γ hWin (mulChart a) h) = chg γ hWin (mulChart ((a * b : ℝ) : ℂ)) h := by
  rw [chg_comp γ (conf_mul_half ha) (conf_mul_half hb)]
  congr 1
  funext z
  simp [mulChart, mul_assoc]

theorem Scales.dil {γ : ℝ} {h : HField} (H : Scales γ h) {b : ℝ} (hb : 0 < b) : Scales γ (chg γ hWin (mulChart b) h) := by
  intro a ha s
  rw [dil_dil γ hb ha]
  refine ⟨(H _ (mul_pos hb ha) s).1.trans (H _ hb s).1.symm, fun x => ?_⟩
  rw [(H _ (mul_pos hb ha) s).2, (H _ hb s).2, mul_assoc]

/-! ## Positions on the banks -/

theorem tsum_occupied (r : RawChain HField) (P : ℕ → Prop) (v : ℕ → ℝ≥0∞) :
    (∑' j, if (r j).isSome ∧ P j then v j else 0) = ∑' j : {j // (r j).isSome}, if P j then v j else 0 := by
  have h := tsum_subtype {j | (r j).isSome} fun j => if P j then v j else 0
  refine Eq.trans (tsum_congr fun j => ?_) h.symm
  by_cases hj : (r j).isSome <;> simp [indicator, hj]

theorem bankPos_same {γ : ℝ} {r r' : RawChain HField} (e : {m // (r m).isSome} ≃ {m // (r' m).isSome}) {a : {m // (r m).isSome} → ℝ}
    (ha : ∀ m, 0 < a m) (hf : ∀ m, fieldAt r' (e m) = chg γ hWin (mulChart (a m)) (fieldAt r m))
    (hl : ∀ m m' : {m // (r m).isSome}, lab r m < lab r m' ↔ lab r' (e m) < lab r' (e m'))
    (hs : ∀ m : {m // (r m).isSome}, Scales γ (fieldAt r m)) (s : Side) (m : {m // (r m).isSome}) (x : ℝ) :
    bankPos γ r' s (e m) ((a m)⁻¹ * x) = bankPos γ r s m x := by
  unfold bankPos
  rw [hf m, (hs m _ (ha m) s).2, mul_inv_cancel_left₀ (ha m).ne', tsum_occupied, tsum_occupied, ← e.tsum_eq]
  congr 1
  refine tsum_congr fun j => ?_
  rw [hf j, (hs j _ (ha j) s).1]
  simp only [hl]

/-! ## Two clocks -/

theorem exists_clock {μ μ' : Measure ℝ} (h : LengthClock μ) (h' : LengthClock μ') :
    ∃ φ : ℝ → ℝ, Lib.N62_7Fin.Clk φ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, μ' (Iic t') = μ (Iic t) → φ t = t' := by
  have hex : ∀ t, ∃ t', t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 ∧ (μ' (Iic t')).toReal = (μ (Iic t)).toReal := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · have h1 : (μ (Iic t)).toReal ∈ (fun t => (μ' (Iic t)).toReal) '' Ioo 0 1 := by
        rw [h'.onto, ← h.onto]; exact ⟨t, ht, rfl⟩
      obtain ⟨t', h2, h3⟩ := h1
      exact ⟨t', fun _ => ⟨h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose f hf using hex
  let φ : ℝ → ℝ := fun t => if t ∈ Ioo (0 : ℝ) 1 then f t else t
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, φ t = f t := fun t ht => ite_eq_left ht
  have h0 : φ 0 = 0 := ite_eq_right fun h => lt_irrefl _ h.1
  have h1 : φ 1 = 1 := ite_eq_right fun h => lt_irrefl _ h.2
  have hsplit : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le ht.2 with h2 | h2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h, h2⟩)
  have huniq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, (μ' (Iic t')).toReal = (μ (Iic t)).toReal → φ t = t' := fun t ht t' ht' e => by
    rw [hin t ht]
    exact h'.mono.injOn (hf t ht).1 ht' ((hf t ht).2.trans e.symm)
  have hmaps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht => by
    rcases hsplit t ht with rfl | rfl | h
    · rw [h0]; exact ht
    · rw [h1]; exact ht
    · rw [hin t h]; exact Ioo_subset_Icc_self (hf t h).1
  refine ⟨φ, ⟨fun t ht u hu htu => ?_, hmaps, fun t' ht' => ?_⟩, fun t ht t' ht' e => huniq t ht t' ht' (by rw [e])⟩
  · rcases hsplit t ht with rfl | rfl | h2
    · rw [h0]; exact (hmaps hu).1
    · rw [le_antisymm hu.2 htu]
    · rcases hsplit u hu with rfl | rfl | h3
      · exact absurd htu (not_le.2 h2.1)
      · rw [h1]; exact (hmaps ht).2
      · rw [hin t h2, hin u h3]
        refine (h'.mono.le_iff_le (hf t h2).1 (hf u h3).1).1 ?_
        show (μ' (Iic (f t))).toReal ≤ (μ' (Iic (f u))).toReal
        rw [(hf t h2).2, (hf u h3).2]
        exact (h.mono.le_iff_le h2 h3).2 htu
  · rcases hsplit t' ht' with rfl | rfl | h2
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
    · have h3 : (μ' (Iic t')).toReal ∈ (fun t => (μ (Iic t)).toReal) '' Ioo 0 1 := by
        rw [h.onto, ← h'.onto]; exact ⟨t', h2, rfl⟩
      obtain ⟨t, ht, e⟩ := h3
      exact ⟨t, Ioo_subset_Icc_self ht, huniq t ht t' h2 e.symm⟩

/-! ## Fields -/

/-- Two fields which agree near every point are equal. -/
theorem ext_local {U : Window} {f g : Fld U}
    (H : ∀ z ∈ points U, ∃ V : Window, V ≤ U ∧ z ∈ points V ∧ restrictField V f = restrictField V g) : f = g := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  choose! V hVU hzV hV using H
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun w => points (V w)) fun w hw =>
    (V w).isOpen.mem_nhds (hzV w (φ.tsupport_subset hw))
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport φ)
    (fun q : t => points (V q)) (fun q => (V q).isOpen) (fun w hw => by
      obtain ⟨q, hq, hw'⟩ := mem_iUnion₂.1 (hcov hw)
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hw'⟩)
  have hsm : ∀ q : t, ContDiff ℝ ∞ (p q) := fun q => (p q).contMDiff.contDiff
  let τ : ∀ q : t, Test (V q) := fun q => ⟨fun w => φ w * p q w, φ.contDiff.mul (hsm q), φ.hasCompactSupport.mul_right,
    tsupport_mul_subset_right.trans (hp q)⟩
  have hle : ∀ q : t, V q ≤ U := fun q => hVU _ (φ.tsupport_subset (ht q q.2))
  have hsum : φ = ∑ q : t, asTest U (τ q) := by
    ext w
    have e0 : ∀ I : Finset t, (∑ q ∈ I, asTest U (τ q)) w = ∑ q ∈ I, asTest U (τ q) w := fun I => by
      induction I using Finset.induction_on with
      | empty => rfl
      | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [e0]
    have e1 : ∀ q : t, asTest U (τ q) w = φ w * p q w := fun q => Lib.N4_7.asTest_apply (hle q) (τ q) w
    simp only [e1, ← Finset.mul_sum]
    by_cases hw : w ∈ tsupport φ
    · have h1 := p.sum_eq_one hw
      rw [finsum_eq_sum_of_fintype] at h1
      rw [h1, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Lib.N2_3R.restrictField_apply (hle q) f, ← Lib.N2_3R.restrictField_apply (hle q) g, hV _ (φ.tsupport_subset (ht q q.2))]

/-- Fields which agree in a chart agree on its image. -/
theorem rest_of_chart {γ : ℝ} {U V W : Window} {F : ℂ → ℂ} (hF : Conf F W U) (hV : F '' points W = points V) {h h' : Fld U}
    (he : chg γ W F h = chg γ W F h') : restrictField V h = restrictField V h' := by
  have hVU : V ≤ U := fun z hz => by
    obtain ⟨w, hw, rfl⟩ : z ∈ F '' points W := hV ▸ hz
    exact hF.maps hw
  let G := Function.invFunOn F (points W)
  have hG : ∀ z ∈ points V, G z ∈ points W ∧ F (G z) = z := fun z hz => by
    have h1 : z ∈ F '' points W := hV ▸ hz
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have hc : Conf G V W := by
    refine ⟨?_, fun z hz w hw e => ?_, fun z hz => (hG z hz).1⟩
    · have h1 := Lib.N79_1Ring.differentiableOn_invFunOn W.isOpen hF.diff hF.inj
      have hV' : F '' (W : Set ℂ) = points V := hV
      rwa [hV'] at h1
    · rw [← (hG z hz).2, ← (hG w hw).2, e]
  have key : ∀ k : Fld U, chg γ V G (chg γ W F k) = restrictField V k := fun k => by
    rw [chg_comp γ hF hc, ← S03S2.chg_incl γ hVU k]
    exact S13C0.chg_congr k fun z hz => (hG z hz).2
  rw [← key, ← key, he]

/-! ## Charts after a dilation -/

theorem unif_dil {F : SphereMap} {U : Region} (h : Extended F half U) {b : ℝ} (hb : 0 < b) :
    Extended (F ∘ S16RB.mul b) half U := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hc := continuous_mulSph hb'
  have hb1 : BijOn (S16RB.mul b) half half := by
    have := (S16RB.mul_inj hb').injOn.bijOn_image (s := half)
    rwa [S16RB.half_mul hb] at this
  refine ⟨⟨h1, h2, h3.comp hb1, h4.comp hc.continuousOn hb1.mapsTo, fun z hz hne => ?_⟩, h6.comp hc.continuousOn (hb1.mapsTo.closure hc)⟩
  have h7 : pt (b * z) ∈ half := hb1.mapsTo hz
  have h8 : localCoord (F ∘ S16RB.mul b) = localCoord F ∘ fun w => (b : ℂ) * w := rfl
  rw [h8]
  exact (h5 _ h7 hne).comp z (differentiableAt_id.const_mul (b : ℂ))

end MoT.S16C6
