import IGBlueprint.Lib.N72_0FinBas
import IGBlueprint.Lib.N33_1FinISlv

/-!
# Node 72.0: one mark, without the marks of weight zero

`drop_law`: what holds almost surely for the driver of the word with the marks `0` (weight `0`), `g` (weight `ρ`), `2π` (weight `0`) holds for the driver of the
word with the one mark. `one_banks`: so the lifted path of a word with one mark has banks, if the weight is at least the critical one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Bas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N40_2Rep (PastR)
open InteractingSLE.Sec2.Assembly (PCode)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_2Fin (markedWord markedLaw marked_legal marked_fst drift Stm72_2)

variable {q μ g ρ : ℝ}

/-- One mark between two marks of weight zero. -/
def mk3 (g ρ : ℝ) : CircleWord := ⟨0, [(0, 0, 0), (g, ρ, 0), (fullTurn, 0, 0)]⟩

/-- Keep the middle force only. -/
def drp (r : Radial) : Radial := ⟨r.W, fun i t => if i = 0 then r.V 1 t - 2 * π else 0, r.life⟩

def drpQ (z : PastR) : PastR := (z.1, fun i s => if i = 0 then z.2.1 1 s - 2 * π else 0, z.2.2)

theorem meas_drpQ : Measurable drpQ := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_ measurable_snd.snd)
  refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact ((measurable_pi_apply s).comp ((measurable_pi_apply 1).comp measurable_snd.fst)).sub_const _
  · simp only [hi, ite_false]; exact measurable_const

theorem past_drp (r : Radial) (t : ℝ≥0) : (drp r).past t = drpQ (r.past t) := by
  unfold drp drpQ Radial.past
  rfl

theorem drp_cont {r : Radial} (h : Continuous r.W ∧ ∀ i, Continuous (r.V i)) : Continuous (drp r).W ∧ ∀ i, Continuous ((drp r).V i) := by
  refine ⟨h.1, fun i => ?_⟩
  by_cases hi : i = 0
  · simp only [drp, hi, ite_true]; exact (h.2 1).sub continuous_const
  · simp only [drp, hi, ite_false]; exact continuous_const

theorem meas_drp {Ω : Type} [MeasurableSpace Ω] {X : Ω → Radial} (hX : Measurable X) (hc : ∀ x, Continuous (X x).W ∧ ∀ i, Continuous ((X x).V i)) :
    Measurable fun x => drp (X x) := by
  have hm : Measurable fun x => ((drp (X x)).W, (drp (X x)).V, (drp (X x)).life, decide (Continuous (drp (X x)).W ∧ ∀ i, Continuous ((drp (X x)).V i))) := by
    have e : (fun x => ((drp (X x)).W, (drp (X x)).V, (drp (X x)).life, decide (Continuous (drp (X x)).W ∧ ∀ i, Continuous ((drp (X x)).V i)))) =
        (fun z : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool =>
          ((z.1, fun i s => if i = 0 then z.2.1 1 s - 2 * π else 0, z.2.2.1, true) : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ × Bool)) ∘
        (fun r : Radial => (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i)))) ∘ X := by
      funext x
      simp only [Function.comp_apply, Prod.mk.injEq]
      exact ⟨rfl, rfl, rfl, decide_eq_true (drp_cont (hc x))⟩
    rw [e]
    refine Measurable.comp ?_ (RadTransfer.measurable_obs.comp hX)
    refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.snd.fst.prodMk measurable_const))
    refine Measurable.of_eval fun i => Measurable.of_eval fun s => ?_
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact ((measurable_pi_apply s).comp ((measurable_pi_apply 1).comp measurable_snd.fst)).sub_const _
    · simp only [hi, ite_false]; exact measurable_const
  intro S hS
  obtain ⟨T, hT, rfl⟩ := hS
  exact hm hT

theorem gap_mid (r : Radial) : r.gap (mk3 g ρ) (1 : Fin 3) = fun t => r.V 1 t - r.W t := by
  funext t; show r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _; simp

theorem gap_drp (r : Radial) : (drp r).gap (CircleWord.reciprocal 0 (g - 2 * π) ρ) (0 : Fin 1) = r.gap (mk3 g ρ) (1 : Fin 3) := by
  rw [gap_mid]
  funext t; show (r.V 1 t - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - r.W t = _; simp

theorem at_drp (r : Radial) (t : ℝ≥0) (x : ℝ) :
    ((drp r).atCut (CircleWord.reciprocal 0 (g - 2 * π) ρ) t).atGap x = (r.atCut (mk3 g ρ) t).atGap x := by
  rw [N33_1Fin.cut_atGap, N33_1Fin.cut_atGap]
  have e1 : (∑ i : (CircleWord.reciprocal 0 (g - 2 * π) ρ).Idx, if (drp r).gap _ i t = x then (CircleWord.reciprocal 0 (g - 2 * π) ρ).ρ i else 0) =
      if (drp r).gap (CircleWord.reciprocal 0 (g - 2 * π) ρ) (0 : Fin 1) t = x then ρ else 0 := Fin.sum_univ_one _
  have e2 : (∑ i : (mk3 g ρ).Idx, if r.gap (mk3 g ρ) i t = x then (mk3 g ρ).ρ i else 0) =
      (if r.gap (mk3 g ρ) (0 : Fin 3) t = x then 0 else 0) + (if r.gap (mk3 g ρ) (1 : Fin 3) t = x then ρ else 0) +
        (if r.gap (mk3 g ρ) (2 : Fin 3) t = x then 0 else 0) := Fin.sum_univ_three _
  rw [e1, e2, gap_drp]; simp

theorem solves_drp {r : Radial} {B : Angle} (h : r.solves q μ (mk3 g ρ) B) : (drp r).solves q μ (CircleWord.reciprocal 0 (g - 2 * π) ρ) B := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hc := drp_cont ⟨h1, h2⟩
  refine ⟨⟨hc.1, hc.2, fun i hi => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
  · have hi : 1 ≤ i := hi
    funext t; show (if i = 0 then _ else (0:ℝ)) = 0; rw [ite_eq_right (by omega)]
  · obtain ⟨h6, h7⟩ := h4 t ht
    refine ⟨h6, fun i => ?_⟩
    show (if i = 0 then _ else (0:ℝ)) = if i = 0 then _ else 0
    rw [h7 1]; rfl
  · obtain ⟨h6, h7, h8, h10⟩ := h5 t ht
    have h9 := h6.2 ((finCongr (N33_1Fin.cut_len r (mk3 g ρ) t)).symm (1 : Fin 3))
    rw [N33_1Fin.cut_gap] at h9
    have h9' : r.gap (mk3 g ρ) (1 : Fin 3) t ∈ Icc 0 (2 * π) := h9
    refine ⟨N33_1Fin.cut_ordered (fun i j hij => ?_) fun i => ?_, ?_, fun i => ?_, ?_⟩
    · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j; exact le_rfl
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [gap_drp]; exact h9'
    · unfold CircleWord.killed
      rw [at_drp, at_drp]; exact h7
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      obtain ⟨a1, a2⟩ := h8 (1 : Fin 3)
      rw [gap_drp]
      refine ⟨a1, ?_⟩
      show r.V 1 t - 2 * π = (g - 2 * π) + _
      have a3 : r.V 1 t = g + cotInt (r.gap (mk3 g ρ) (1 : Fin 3)) t := a2
      rw [a3]; ring
    · have e1 : (∑ i : (CircleWord.reciprocal 0 (g - 2 * π) ρ).Idx, (CircleWord.reciprocal 0 (g - 2 * π) ρ).ρ i * cotInt ((drp r).gap (CircleWord.reciprocal 0 (g - 2 * π) ρ) i) t) =
          ρ * cotInt ((drp r).gap (CircleWord.reciprocal 0 (g - 2 * π) ρ) (0 : Fin 1)) t := Fin.sum_univ_one _
      have e2 : (∑ i : (mk3 g ρ).Idx, (mk3 g ρ).ρ i * cotInt (r.gap (mk3 g ρ) i) t) =
          0 * cotInt (r.gap (mk3 g ρ) (0 : Fin 3)) t + ρ * cotInt (r.gap (mk3 g ρ) (1 : Fin 3)) t + 0 * cotInt (r.gap (mk3 g ρ) (2 : Fin 3)) t := Fin.sum_univ_three _
      rw [e1, gap_drp]
      rw [e2] at h10
      show r.W t = 0 + _ + _ - _
      rw [h10]; show (0:ℝ) + _ + _ - _ = _; ring

/-- **What holds for the driver with the two marks of weight zero holds for the driver without them.** -/
theorem drop_law (hq : 0 < q) (ha : (mk3 g ρ).legal) (hb : (CircleWord.reciprocal 0 (g - 2 * π) ρ).legal) {Q : Angle → Prop}
    (h : ∀ᵐ r ∂radial q μ (mk3 g ρ), Q r.W) : ∀ᵐ r ∂radial q μ (CircleWord.reciprocal 0 (g - 2 * π) ρ), Q r.W := by
  obtain ⟨P, hP, F, X, hs, hc, hL⟩ := exists_radialCode_experiment (μ := μ) hq ha.1 (N24_2Fin.not_killed_of_legal ha)
  have hY := meas_drp hs.2.1 hc
  have hlaw : RadialLaw q μ (CircleWord.reciprocal 0 (g - 2 * π) ρ) (P.map fun x => drp (X x)) := by
    refine ⟨⟨PCode, inferInstance, P⟩, F, fun x => drp (X x), codeNoise, ⟨hP, hY, hs.2.2.1, fun t => ?_, hs.2.2.2.2.mono fun _ h => solves_drp h⟩, hY.aemeasurable, rfl⟩
    show Measurable[F t] fun x => (drp (X x)).past t
    have e : (fun x => (drp (X x)).past t) = drpQ ∘ fun x => (X x).past t := funext fun x => past_drp _ _
    rw [e]; exact meas_drpQ.comp (hs.2.2.2.1 t)
  have hL' : radial q μ (CircleWord.reciprocal 0 (g - 2 * π) ρ) = P.map fun x => drp (X x) := radialLaw_unique hq (N40_2Rep.radial_spec hq hb.1) hlaw
  let c : Radial → (ℚ → ℝ) := fun r s => r.W (s : ℝ).toNNReal
  have hcm : Measurable c := measurable_pi_iff.2 fun _ => LbFin.measurable_W_apply _
  rw [← hL] at h
  have h1 : ∀ᵐ x ∂P, ∀ W : Angle, Continuous W → (∀ s : ℚ, W (s : ℝ).toNNReal = c (drp (X x)) s) → Q W := by
    filter_upwards [ae_of_ae_map hs.2.1.aemeasurable h] with x hx W hW e
    have : W = (X x).W := by
      have := Vis.W_of_cd (r := ⟨W, 0, 0⟩) (r' := X x) hW (hc x).1 e; exact this
    rw [this]; exact hx
  have h2 := AeFactor.ae_map_of_ae (hcm.comp hY) (p := fun z => ∀ W : Angle, Continuous W → (∀ s : ℚ, W (s : ℝ).toNNReal = z s) → Q W) h1
  rw [← Measure.map_map hcm hY, ← hL'] at h2
  filter_upwards [ae_of_ae_map hcm.aemeasurable h2, Vis.all_gen (μ := μ) hq hb] with r h3 h4 using h3 r.W h4.cont fun _ => rfl

/-- The profile with one mark. -/
def prf (K b ρ g : ℝ) : ConeProfile := ⟨K, (ρ + 2) * lam K, -b, ⟨[], []⟩, g⟩

theorem prf_c {K b : ℝ} (hK : 4 < K) : (prf K b ρ g).c = ρ := by
  have hl : lam K ≠ 0 := (N17_1Fin.lam_pos (by linarith)).ne'
  show (ρ + 2) * lam K / lam K - 2 = ρ
  rw [mul_div_cancel_right₀ _ hl]; ring

theorem prf_word {K b : ℝ} (hK : 4 < K) : markedWord (prf K b ρ g) = mk3 g ρ := by
  have h1 : ∀ s, (prf K b ρ g).word.total s = 0 := fun s => by
    unfold Word.total prf; cases s <;> rfl
  unfold markedWord ConeProfile.circular
  rw [h1, h1, prf_c hK]
  unfold mk3 prf
  simp

theorem prf_good {K b : ℝ} (hK : 4 < K) (hρ : -2 < ρ) (hg : g ∈ Ioo 0 (2 * π)) : (prf K b ρ g).good := by
  have h1 : ∀ s, (prf K b ρ g).word.total s = 0 := fun s => by
    unfold Word.total prf; cases s <;> rfl
  have hci : (prf K b ρ g).circular = ⟨0, [(g, ρ, 0)]⟩ := by
    unfold ConeProfile.circular
    rw [h1, h1, prf_c hK]; unfold prf; simp
  refine ⟨hK, hg.1, hg.2, ?_, ?_, ?_, fun s t _ => ?_⟩
  · unfold Word.ordered InteractingSLE.IsOrderedForceWord prf
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> exact i.elim0
  · rintro s x ⟨b, hb⟩; cases s <;> exact absurd hb List.not_mem_nil
  · rw [hci]
    refine ⟨fun i j _ => ?_, fun i => ?_⟩
    · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j; exact le_rfl
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      show g + 2 * π * ((0 : ℤ) : ℝ) - 0 ∈ _
      simp only [Int.cast_zero, mul_zero, add_zero, sub_zero]; exact ⟨hg.1.le, hg.2.le⟩
  · have : (prf K b ρ g).word.cum s t = 0 := by unfold Word.cum prf; cases s <;> rfl
    rw [this, prf_c hK]; exact ⟨by norm_num, by linarith⟩

/-- **The banks of a word with one mark.** -/
theorem one_banks (h72 : Stm72_2) {K : ℝ} (hK : 4 < K) (b : ℝ) (hρ : avoid K ≤ ρ) (hg : g ∈ Ioo 0 (2 * π)) :
    ∀ᵐ r ∂radial K (b / √K) (CircleWord.reciprocal 0 (g - 2 * π) ρ), AllGen r.W ∧ ∃ Z, Is Z (liftC r) := by
  have hρ' : -2 < ρ := by unfold avoid at hρ; linarith
  have hp := prf_good (b := b) hK hρ' hg
  have h1 := base h72 hp (by show avoid K ≤ _; rw [prf_c hK]; exact hρ)
  have hl := marked_legal hp (by rw [prf_c hK]; exact hρ')
  have hb : (CircleWord.reciprocal 0 (g - 2 * π) ρ).legal := N28_2P3.one_legal hρ' (by constructor <;> linarith [hg.1, hg.2])
  have e1 : drift (prf K b ρ g) = b / √K := by unfold drift prf; rw [neg_neg]
  have hf := marked_fst hp
  rw [e1, show (prf K b ρ g).K = K from rfl, prf_word hK] at hf
  rw [prf_word hK] at hl
  have hK0 : 0 < K := by linarith
  let Q : Angle → Prop := fun W => AllGen W ∧ ∃ Z, Is Z (liftC ⟨W, 0, 0⟩)
  have h2 : ∀ᵐ x ∂markedLaw (prf K b ρ g), Q x.1.W := h1.mono fun x hx => ⟨hx.gen, hx.banks⟩
  have h3 : ∀ᵐ r ∂radial K (b / √K) (mk3 g ρ), Q r.W := by
    obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hl
    have hR := N24_2Fin.ae_rg (μ := b / √K) hK0 hε hcl
    have hsp := N35_2Fin.diskK_spec K (-(prf K b ρ g).b) (prf K b ρ g).C hK0
    have hpr : IsProbabilityMeasure (markedLaw (prf K b ρ g)) := hsp.1.2 _ (N72_2Fin.marked_ordered hp)
    have hs1 : N22_1Fin.StdAe (radial K (b / √K) (mk3 g ρ)) := N24_2Fin.stdAe_radial (hR.mono fun _ h => h.gp.cset)
    rw [← hf] at hR hs1 ⊢
    exact N22_1Fin.ae_map_of_ae' (p := fun r : Radial => Q r.W) measurable_fst (N24_2Fin.stdAe_pair ((ae_of_ae_map measurable_fst.aemeasurable hR).mono fun x hx => hx.gp.cset)) hs1 h2
  filter_upwards [drop_law hK0 hl hb h3] with r hr using hr

end IGBlueprint.Lib.N72_0Fin.Bas
