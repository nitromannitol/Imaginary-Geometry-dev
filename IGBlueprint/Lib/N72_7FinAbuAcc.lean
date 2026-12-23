import IGBlueprint.Lib.N72_3FinRooNeb
import IGBlueprint.Lib.N72_3FinRooLiv
import IGBlueprint.Lib.N72_3FinLapUni
import IGBlueprint.Lib.N72_3FinDefs
import IGBlueprint.Lib.N23_1AccessAtCut

/-!
# Node 72.7, `AbkNulR`: the place of a point of the circle, read from the past

`no_late`: if the lifted path has met the level `x₁ > 0`, then a level `η ∈ (0, x₁)` which it meets later was met before too. `acc v y z`: the place on the circle, at the time of
the record `z`, of the point `cis y` seen from the time `v` on; it is a Borel function of the record (`measurable_acc`), and it is `cis (W T + 2π η)` if `η` is the place of `y`
in turns and the point is not met up to `T` (`acc_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abu

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv radialCoverInv_spec accessRead measurable_accessRead accessRead_stopped_eq)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep continuousOn_backre coverStep_self cis_eq_exp)
open IGBlueprint.Lib.N72_3Fin (Rec)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_real back_order acc_inj)

theorem cv_iff {r : Radial} {t : ℝ≥0} {x : ℝ} : cv r t = (x : ℂ) ↔ radialCoverInv r.W t (r.W t) = ((r.W 0 + 2 * π * x : ℝ) : ℂ) := by
  have hf : (fullTurn : ℂ) ≠ 0 := by unfold fullTurn; exact_mod_cast Real.two_pi_pos.ne'
  show (radialCoverInv r.W t (r.W t) - r.W 0) / fullTurn = _ ↔ _
  rw [div_eq_iff hf, sub_eq_iff_eq_add]
  have : (x : ℂ) * fullTurn + r.W 0 = ((r.W 0 + 2 * π * x : ℝ) : ℂ) := by unfold fullTurn; push_cast; ring
  rw [this]

/-- **No late visit below a visited level.** -/
theorem no_late {r : Radial} (hA : AllGen r.W) {t₁ t : ℝ≥0} (ht : t₁ ≤ t) {η x₁ : ℝ} (hη : 0 < η) (hx : η < x₁) (h1 : cv r t₁ = (x₁ : ℂ)) (h : cv r t = (η : ℂ)) :
    ∃ u ≤ t₁, cv r u = (η : ℂ) := by
  have hpi := Real.pi_pos
  have e1 := cv_iff.1 h1
  have e := cv_iff.1 h
  let g : ℝ → ℝ := fun u => (coverStep r.W u.toNNReal t (r.W t)).re - r.W u.toNNReal
  have hg : ContinuousOn g (Icc 0 (t₁ : ℝ)) := (continuousOn_backre hA t (r.W t) (NNReal.coe_le_coe.2 ht)).sub (hA.cont.comp continuous_real_toNNReal).continuousOn
  have g1 : g t₁ ≤ 0 := by
    have h3 := (back_real hA e ht).2
    have h4 := back_order hA h3 e1 (by nlinarith)
    show (coverStep r.W (t₁ : ℝ).toNNReal t (r.W t)).re - r.W (t₁ : ℝ).toNNReal ≤ 0
    rw [Real.toNNReal_coe]; linarith
  have g0 : 0 ≤ g 0 := by
    have h3 := (back_real hA e (u := 0) bot_le).2
    have h5 : ∀ x : ℝ, radialCoverInv r.W 0 (x : ℂ) = x := fun x => by
      have := coverStep_self hA 0 (z := (x : ℂ)) (by simp)
      unfold coverStep at this
      rwa [N23_1Fin.shiftW_zero, tsub_zero] at this
    rw [h5] at h3
    have h6 : (coverStep r.W 0 t (r.W t)).re = r.W 0 + 2 * π * η := by exact_mod_cast h3
    show 0 ≤ (coverStep r.W (0 : ℝ).toNNReal t (r.W t)).re - r.W (0 : ℝ).toNNReal
    rw [Real.toNNReal_zero, h6]; nlinarith
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' t₁.2 hg ⟨g1, g0⟩
  have hut : u.toNNReal ≤ t₁ := Real.toNNReal_le_iff_le_coe.2 hu.2
  refine ⟨u.toNNReal, hut, cv_iff.2 ?_⟩
  have h7 := (back_real hA e (hut.trans ht)).2
  rwa [show (coverStep r.W u.toNNReal t (r.W t)).re = r.W u.toNNReal from sub_eq_zero.1 hu0] at h7

/-! ### The place read from the past -/

/-- Dyadic times below `t`. -/
def sn (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * (n + 1)⌋₊ : ℝ≥0) / (n + 1)

theorem sn_le (n : ℕ) (t : ℝ≥0) : sn n t ≤ t := by
  unfold sn
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le bot_le

theorem sn_lim (t : ℝ≥0) : Tendsto (fun n => sn n t) atTop (𝓝 t) := by
  have h1 : ∀ n : ℕ, (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ sn n t := fun n => by
    have h2 := (Nat.lt_floor_add_one (t * (n + 1))).le
    have h3 : (t : ℝ) * (n + 1) ≤ (⌊t * (n + 1)⌋₊ : ℝ) + 1 := by exact_mod_cast h2
    have hn : (0 : ℝ) < n + 1 := by positivity
    unfold sn
    push_cast
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]; exact h3
  refine NNReal.tendsto_coe.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) ?_ tendsto_const_nhds h1 fun n => NNReal.coe_le_coe.2 (sn_le n t))
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The place of `cis y` at a dyadic time before the end `x.1` of the driver `x.2`, from the time `v` on. -/
def sel (v : ℝ≥0) (y : ℝ) (n : ℕ) (x : ℝ≥0 × (ℝ≥0 → ℝ)) : ℂ :=
  accessRead (sn n (x.1 - v)) (cis y) fun u => x.2 (v + min u (sn n (x.1 - v)))

/-- The place of `cis y` at the time of the record, from the time `v` on. -/
def acc (v : ℝ≥0) (y : ℝ) (z : Rec) : ℂ := limUnder atTop fun n => sel v y n (z.1, z.2.1.1)

/-- A family of Borel functions of the driver, read at a time with countably many values. -/
theorem measurable_dy {G : ℝ≥0 → (ℝ≥0 → ℝ) → ℂ} (hG : ∀ s, Measurable (G s)) {m : ℝ≥0 → ℕ} (hm : Measurable m) (q : ℕ → ℝ≥0) (v : ℝ≥0) :
    Measurable fun x : ℝ≥0 × (ℝ≥0 → ℝ) => G (q (m x.1)) fun u => x.2 (v + min u (q (m x.1))) := by
  let F : ℕ × (ℝ≥0 × (ℝ≥0 → ℝ)) → ℂ := fun p => G (q p.1) fun u => p.2.2 (v + min u (q p.1))
  have h1 : Measurable F := measurable_from_prod_countable_right fun k => by
    have h3 : Measurable fun x : ℝ≥0 × (ℝ≥0 → ℝ) => fun u => x.2 (v + min u (q k)) := Measurable.of_eval fun u => (measurable_pi_apply _).comp measurable_snd
    exact (hG (q k)).comp h3
  have h2 : Measurable fun x : ℝ≥0 × (ℝ≥0 → ℝ) => (m x.1, x) := (hm.comp measurable_fst).prodMk measurable_id
  exact h1.comp h2

theorem measurable_sel (v : ℝ≥0) (y : ℝ) (n : ℕ) : Measurable (sel v y n) := by
  have h0 : Measurable fun t : ℝ≥0 => (t - v) * ((n : ℝ≥0) + 1) := by fun_prop
  have h1 : Measurable fun t : ℝ≥0 => ⌊(t - v) * ((n : ℝ≥0) + 1)⌋₊ := Nat.measurable_floor.comp h0
  have h2 := measurable_dy (fun s => measurable_accessRead s (cis y)) h1 (fun k => (k : ℝ≥0) / (n + 1)) v
  have e : sel v y n = fun x => accessRead (((⌊(x.1 - v) * ((n : ℝ≥0) + 1)⌋₊ : ℕ) : ℝ≥0) / (n + 1)) (cis y) fun u =>
      x.2 (v + min u (((⌊(x.1 - v) * ((n : ℝ≥0) + 1)⌋₊ : ℕ) : ℝ≥0) / (n + 1))) := by
    funext x; unfold sel sn; rfl
  rw [e]
  exact h2

theorem measurable_acc (v : ℝ≥0) (y : ℝ) : Measurable (acc v y) := by
  have h1 : Measurable fun x => limUnder atTop fun n => sel v y n x :=
    (StronglyMeasurable.limUnder (l := atTop) (f := sel v y) fun n => (measurable_sel v y n).stronglyMeasurable).measurable
  have h2 : Measurable fun z : Rec => (z.1, z.2.1.1) := measurable_fst.prodMk measurable_snd.fst.fst
  exact h1.comp h2

/-- **The reading is the place.** -/
theorem acc_eq {r : Radial} (hA : AllGen r.W) (a : CircleWord) {v T : ℝ≥0} (hv : v ≤ T) {y η : ℝ} (hno : ∀ u ≤ T - v, (r.rest v).tip u ≠ cis y)
    (h : N72_3Fin.Lap.em (r.rest v).W (T - v) η = (y : ℂ)) : acc v y (r.record a T) = cis (r.W T + 2 * π * η) := by
  set W := (r.rest v).W with hW
  have hB : AllGen W := N28_1Fin.allGen_shift hA v
  set t := T - v with ht
  have hvt : v + t = T := add_tsub_cancel_of_le hv
  have hWt : W t = r.W T := by show r.W (v + t) = _; rw [hvt]
  set b : ℝ := r.W T + 2 * π * η with hb
  have h0 : radialCoverInv W t (b : ℂ) = y := by
    rw [← h]; unfold N72_3Fin.Lap.em
    rw [hWt, hb]; push_cast; rfl
  let θ : ℝ → ℝ := fun u => (coverStep W u.toNNReal t b).re
  have hθ : ContinuousOn θ (Icc 0 (t : ℝ)) := continuousOn_backre hB t b le_rfl
  have hθt : θ t = b := by
    show (coverStep W (t : ℝ).toNNReal t b).re = b
    rw [Real.toNNReal_coe, coverStep_self hB t (by simp), Complex.ofReal_re]
  have key : ∀ s ≤ t, accessRead s (cis y) (fun u => W (min u s)) = cis (θ s) := fun s hs => by
    have h1 : radialCoverInv W s (θ s : ℂ) = y := by
      have := (back_real hB h0 hs).2
      show radialCoverInv W s ((coverStep W (s : ℝ).toNNReal t b).re : ℂ) = y
      rwa [Real.toNNReal_coe]
    obtain ⟨-, -, -, -, -, s6, s7⟩ := radialCoverInv_spec hB.cont (hB.gen0 s)
    have hin : ∀ x : ℝ, radialInv W s (cis x) = Complex.exp (Complex.I * radialCoverInv W s x) := fun x => by
      rw [s6 x (by simp), cis_eq_exp]
    refine accessRead_stopped_eq hB.cont (hB.gen0 s) (SectorSeparation.cis_mem_circle _) (by rw [hin, h1, cis_eq_exp]) ?_
    have hall : ∀ a ∈ {a ∈ circle | radialInv W s a = cis y}, a = cis (θ s) := by
      rintro a ⟨ha, ha'⟩
      obtain ⟨α, -, rfl⟩ := N28_1Fin.exists_angle 0 ha
      rw [hin, cis_eq_exp] at ha'
      obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq ha'
      have h2 : radialCoverInv W s ((α + 2 * π * (-n : ℤ) : ℝ) : ℂ) = y := by
        have h3 := s7 (α : ℂ) (-n)
        push_cast at h3 ⊢
        rw [h3, hn]; ring
      have h4 := acc_inj hB (fun u hu => hno u (hu.trans hs)) h2 h1
      rw [← h4, N28_1Fin.cis_add_turn]
    exact fun a ha a' ha' => (hall a ha).trans (hall a' ha').symm
  have hrd : ∀ n, sel v y n ((r.record a T).1, (r.record a T).2.1.1) = cis (θ (sn n t)) := fun n => by
    rw [← key _ (sn_le n t)]
    unfold sel
    congr 1
    funext u
    show r.W (min T (v + min u (sn n t))) = r.W (v + min u (sn n t))
    rw [min_eq_right]
    rw [← hvt]; exact add_le_add_right ((min_le_right _ _).trans (sn_le n t)) v
  have hlim : Tendsto (fun n => cis (θ (sn n t))) atTop (𝓝 (cis b)) := by
    have h1 := (hθ t ⟨t.2, le_rfl⟩).tendsto
    rw [hθt] at h1
    have h2 : Tendsto (fun n => ((sn n t : ℝ≥0) : ℝ)) atTop (𝓝[Icc 0 (t : ℝ)] t) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 (sn_lim t), Eventually.of_forall fun n => ⟨(sn n t).2, NNReal.coe_le_coe.2 (sn_le n t)⟩⟩
    exact ((show Continuous cis by unfold cis; fun_prop).tendsto b).comp (h1.comp h2)
  unfold acc
  simp only [hrd]
  exact hlim.limUnder_eq

end IGBlueprint.Lib.N72_7Fin.Abu
