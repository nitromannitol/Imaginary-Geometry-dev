import IGBlueprint.Lib.N78_MzqAna
import IGBlueprint.Lib.N73_1FinSym
import MoT.Anc15Def

/-!
# 15.A3, clause 1, one sample: the path under the change of target

`path_image`: let a stage `a` have a finite lifetime `T`, at which its force point from `x` meets the driver, and let the new horizon of the
change of target be infinite. If the stage `b` has infinite lifetime and the transformed driver, then the path of `b` is the image of the path
of `a` under `z ↦ z/(x-z)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A3

open MoT.Anc InteractingSLE.Zhan.Retarget

local notation "I" => unitInterval

/-! ### The map `z ↦ z/(x-z)` -/

/-- `z/(x-z)` is `z ↦ -1/z`, `z ↦ x z`, `z ↦ z+1`, `z ↦ -1/z` one after the other. -/
theorem toContact_eq {x : ℝ} (hx : 0 < x) :
    toContact x = fun z => exchange (translate 1 (dilation x (exchange z))) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  funext z
  induction z using OnePoint.rec with
  | infty =>
    show realPt (-1) = exchange (translate 1 (dilation x (exchange pole)))
    rw [N6_3.exchange_pole]
    show _ = exchange (pt ((x : ℂ) * 0 + 1))
    rw [mul_zero, zero_add, N6_3.exchange_pt one_ne_zero]
    show pt ((-1 : ℝ) : ℂ) = _
    norm_num
  | coe z =>
    show (if z = (x : ℂ) then pole else pt (z / (x - z))) = exchange (translate 1 (dilation x (exchange (pt z))))
    by_cases h0 : z = 0
    · subst h0
      rw [ite_eq_right hx'.symm, N6_3.exchange_zero]
      show _ = exchange pole
      rw [N6_3.exchange_pole, zero_div]
    · rw [N6_3.exchange_pt h0]
      show _ = exchange (pt ((x : ℂ) * -z⁻¹ + 1))
      by_cases h1 : z = x
      · rw [ite_eq_left h1, h1, show (x : ℂ) * -(x : ℂ)⁻¹ + 1 = 0 by field_simp; ring, N6_3.exchange_zero]
      · have h2 : (x : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
        have h3 : (x : ℂ) * -z⁻¹ + 1 = -((x : ℂ) - z) / z := by field_simp; ring
        have h4 : (x : ℂ) * -z⁻¹ + 1 ≠ 0 := by
          rw [h3]; exact div_ne_zero (neg_ne_zero.2 h2) h0
        rw [ite_eq_right h1, N6_3.exchange_pt h4, h3]
        congr 1
        field_simp

theorem continuous_toContact {x : ℝ} (hx : 0 < x) : Continuous (toContact x) := by
  rw [toContact_eq hx]
  exact N17_2Rev.continuous_exchange.comp ((N5_2.continuous_translate _).comp
    ((N61_1.continuous_dilation hx.ne').comp N17_2Rev.continuous_exchange))

theorem measurable_mapToContact {x : ℝ} (hx : 0 < x) : Measurable fun c : Curve => c.map (toContact x) :=
  N78_Mzq.map_meas (continuous_toContact hx)

/-- `z ↦ z/(x-z)` undoes `w ↦ x w/(1+w)`. -/
theorem toContact_inv {x : ℝ} (hx : 0 < x) {q : ℂ} (hq : q ≠ -1) :
    toContact x (pt (InteractingSLE.Sec7.targetChangeInv x q)) = pt q := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : 1 + q ≠ 0 := fun h => hq (by linear_combination h)
  have h2 : (x : ℂ) - x * q / (1 + q) = x / (1 + q) := by field_simp; ring
  have h3 : (x : ℂ) * q / (1 + q) ≠ x := fun h => by
    rw [h, sub_self] at h2
    exact div_ne_zero hx' h1 h2.symm
  show (if (x : ℂ) * q / (1 + q) = x then pole else pt ((x : ℂ) * q / (1 + q) / (x - x * q / (1 + q)))) = _
  rw [ite_eq_right h3, h2]
  congr 1
  field_simp

/-! ### The raw path of a generated stage -/

theorem raw_tau {a : Stage} (h : a.generated) (t : ℝ≥0) : PathMeasurable.raw a (N15_1.tauI t) = pt (a.η t) := by
  rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated h)]
  have hr : (N15_1.tauI t : ℝ) / (1 - N15_1.tauI t) = t := by
    have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
    show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
    field_simp; ring
  simp only [Stage.fromTime, N15_1.tau_lt_one, ite_true, hr, Real.toNNReal_coe]

theorem raw_one {a : Stage} (h : a.generated) : PathMeasurable.raw a 1 = a.endPoint := by
  rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated h)]
  simp [Stage.fromTime]

/-! ### The path under the change of target -/

theorem path_image {a b : Stage} {vk : ℝ≥0 → ℝ} {x : ℝ} {T : ℝ≥0} (ha : a.generated) (hW : Continuous a.W)
    (hT : a.life = T) (hd : PullData a.W vk x T) (hTn : newHorizon x a.W vk T = ⊤)
    (hb : b.generated) (hbl : b.life = ⊤) (hbW : b.W = newDrv x a.W vk) :
    b.path = a.path.map (toContact x) := by
  have hx := hd.pos
  have hgb : InteractingSLE.IsGeneratingTrace (newDrv x a.W vk) (newHorizon x a.W vk T) b.η := by
    have := hb.1; rwa [hbl, hbW, ← hTn] at this
  have htr : Tendsto (fun t => ‖b.η t‖) atTop atTop := by
    have h1 : Tendsto (((↑) : ℂ → OnePoint ℂ) ∘ b.η) atTop (𝓝 OnePoint.infty) := hb.2.2.2 hbl
    have h2 : Tendsto b.η atTop (coclosedCompact ℂ) := by
      rw [← OnePoint.comap_coe_nhds_infty]; exact tendsto_comap_iff.2 h1
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h2
    exact tendsto_norm_atTop_iff_cobounded.2 h2
  have hga : InteractingSLE.IsGeneratingTrace a.W T a.η := hT ▸ ha.1
  have hpull := hd.isGeneratingTrace_of_top hgb hTn htr
  have heq : ∀ t : ℝ≥0, t ≤ T → a.η t = if (t : ℝ≥0∞) < T then pullTrace x a.W vk b.η t else (x : ℂ) := fun t ht =>
    hga.eq_of_le hpull hW.continuousOn hd.w_zero (ENNReal.coe_le_coe.2 ht)
  have hη : ∀ t < T, toContact x (pt (a.η t)) = pt (b.η (clk (rate x a.W vk) t).toNNReal) := fun t ht => by
    rw [heq t ht.le, ite_eq_left (ENNReal.coe_lt_coe.2 ht)]
    exact toContact_inv hx (hd.ne_neg_one hgb (ENNReal.coe_lt_coe.2 ht))
  have hηT : ∀ t, T ≤ t → a.η t = (x : ℂ) := fun t ht => by
    have h1 := ha.2.2.1 t (by rw [hT]; exact ENNReal.coe_le_coe.2 ht)
    rw [hT, ENNReal.toNNReal_coe, heq T le_rfl, ite_eq_right (lt_irrefl _)] at h1
    exact h1
  have hT0 : 0 < T := by
    rw [pos_iff_ne_zero]; rintro rfl
    rw [ENNReal.coe_zero, newHorizon_zero] at hTn
    exact ENNReal.zero_ne_top hTn
  -- the change of clock
  set C : ℝ≥0 → ℝ≥0 := fun t => (clk (rate x a.W vk) t).toNNReal with hC
  let ψ : I → I := fun u => if h : (u : ℝ) < 1 ∧ ((u : ℝ) / (1 - u)).toNNReal < T then
    N15_1.tauI (C ((u : ℝ) / (1 - u)).toNNReal) else 1
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  have hr : ∀ t : ℝ≥0, (N15_1.tauI t : ℝ) / (1 - N15_1.tauI t) = t := fun t => by
    have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
    show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
    field_simp; ring
  have hψt : ∀ t < T, ψ (N15_1.tauI t) = N15_1.tauI (C t) := fun t ht => by
    simp only [ψ, N15_1.tau_lt_one, hr, Real.toNNReal_coe, ht, and_self, dite_true]
  have hψT : ∀ t, T ≤ t → ψ (N15_1.tauI t) = 1 := fun t ht => by
    simp only [ψ, hr, Real.toNNReal_coe, not_lt.2 ht, and_false, dite_false]
  have hCm : ∀ s t : ℝ≥0, s ≤ t → t < T → C s ≤ C t := fun s t hst ht =>
    Real.toNNReal_le_toNNReal (hd.clk_mono hst (ENNReal.coe_lt_coe.2 ht))
  have hψm : Monotone ψ := by
    intro u v huv
    rcases N16_1Fin.tauI_cases v with rfl | ⟨t', rfl⟩
    · rw [hψ1]; exact unitInterval.le_one'
    rcases N16_1Fin.tauI_cases u with rfl | ⟨t, rfl⟩
    · exact absurd (Subtype.coe_le_coe.2 huv) (not_le.2 (N15_1.tau_lt_one t'))
    have htt : t ≤ t' := N15_1.tau_strictMono.le_iff_le.1 huv
    rcases lt_or_ge t' T with h | h
    · rw [hψt t' h, hψt t (htt.trans_lt h)]
      exact N15_1.tau_strictMono.monotone (hCm t t' htt h)
    · rw [hψT t' h]; exact unitInterval.le_one'
  have hψs : Function.Surjective ψ := by
    intro v
    rcases N16_1Fin.tauI_cases v with rfl | ⟨ρ, rfl⟩
    · exact ⟨1, hψ1⟩
    · obtain ⟨t₀, ht₀, hρ⟩ := exists_lt_clk_of_lt_newHorizon (xk := x) (w := a.W) (vk := vk) (T := (T : ℝ≥0∞)) (u := ρ)
        (by rw [hTn]; exact ENNReal.coe_lt_top)
      have hmem : ρ ∈ Icc 0 (clk (rate x a.W vk) t₀).toNNReal := ⟨zero_le, NNReal.le_toNNReal_of_coe_le hρ.le⟩
      rw [← hd.image_clk_Icc ht₀] at hmem
      obtain ⟨s, hs, hsρ⟩ := hmem
      refine ⟨N15_1.tauI s, ?_⟩
      rw [hψt s (hs.2.trans_lt (ENNReal.coe_lt_coe.1 ht₀))]
      exact congrArg _ hsρ
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨u, hu⟩ := hψs 0
    exact le_antisymm ((hψm (show (0 : I) ≤ u from u.2.1)).trans_eq hu) (ψ 0).2.1
  have hbe : b.endPoint = pole := by simp [Stage.endPoint, hbl]
  have hae : a.endPoint = pt (x : ℂ) := by
    simp only [Stage.endPoint, hT, ENNReal.coe_ne_top, ite_false, ENNReal.toNNReal_coe, hηT T le_rfl]
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha),
    PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb),
    N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _) (continuous_toContact hx).continuousOn]
  refine (N6_3.ofRaw_comp_mono (hψm.continuous_of_surjective hψs) hψm hψ0 hψ1 fun u => ?_).symm
  rw [N17_2Chart.comp_apply]
  rcases N16_1Fin.tauI_cases u with rfl | ⟨t, rfl⟩
  · rw [hψ1, raw_one ha, raw_one hb, hae, hbe]; exact toContact_self x
  · rw [raw_tau ha]
    rcases lt_or_ge t T with h | h
    · rw [hψt t h, raw_tau hb, hη t h]
    · rw [hψT t h, raw_one hb, hbe, hηT t h]; exact toContact_self x

end MoT.S15A3
