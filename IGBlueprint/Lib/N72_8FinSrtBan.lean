import IGBlueprint.Lib.N72_8FinDefs
import IGBlueprint.Lib.N72_8FinWid
import IGBlueprint.Lib.N72_0FinDrp
import IGBlueprint.Lib.N72_5FinTpg

/-!
# Node 72.8, `StartStep`: the banks of a path with one mark

`Banked p`: the statement `shape p x (banks p x)` almost surely (from 72.0 and 72.6). `banks_gap`: from it the banks of the path with one mark at a positive gap (ADAPTED
COPY of `one_banks` of 72.0, there for the weights from the critical one on). `banks_zero`: the same when the mark is at the driver; the profile has the mark on the right
at `0` and a closing of weight 0 (`solves_four`: ADAPTED COPY of `solves_drp` of 72.0 for the word with three marks of weight zero).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Srt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1Fin (AllGen)
open InteractingSLE.Sec2.Assembly (PCode)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_2Fin (marked_legal marked_fst drift)
open IGBlueprint.Lib.N72_0Fin.Bas (mk3 drp drpQ meas_drpQ past_drp drp_cont meas_drp drop_law prf prf_c prf_word prf_good)
open IGBlueprint.Lib.N72_3Fin (Fit)

variable {q μ g ρ : ℝ}

/-- The banks of the marked path exist. -/
def Banked (p : ConeProfile) : Prop := ∀ᵐ x ∂markedLaw p, shape p x (banks p x)

/-- The path has banks. -/
def Bnk (W : Angle) : Prop := AllGen W ∧ ∃ Z, Is Z (liftC ⟨W, 0, 0⟩)

theorem bnk_rad {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) (h : Banked p) : ∀ᵐ r ∂radial p.K (drift p) (N72_2Fin.markedWord p), Bnk r.W := by
  have hK0 : 0 < p.K := by linarith [hp.1]
  have hl := marked_legal hp hc
  have h2 : ∀ᵐ x ∂N72_2Fin.markedLaw p, Bnk x.1.W := by
    filter_upwards [h, fine_ae hp hc] with x h1 h2 using ⟨h2.2.1, _, is_of_shape h2 h1⟩
  obtain ⟨ε, hε, hcl⟩ := N35_2Fin.exists_cls hl
  have hR := N24_2Fin.ae_rg (μ := drift p) hK0 hε hcl
  have hpr : IsProbabilityMeasure (N72_2Fin.markedLaw p) := prob hp hc
  have hs1 : N22_1Fin.StdAe (radial p.K (drift p) (N72_2Fin.markedWord p)) := N24_2Fin.stdAe_radial (hR.mono fun _ h => h.gp.cset)
  rw [← marked_fst hp] at hR hs1 ⊢
  exact N22_1Fin.ae_map_of_ae' (p := fun r : Radial => Bnk r.W) measurable_fst (N24_2Fin.stdAe_pair ((ae_of_ae_map measurable_fst.aemeasurable hR).mono fun x hx => hx.gp.cset)) hs1 h2

/-- **One mark at a positive gap.** -/
theorem banks_gap {K : ℝ} (hK : 4 < K) (b : ℝ) (hρ : -2 < ρ) (hg : g ∈ Ioo 0 (2 * π)) (h : Banked (prf K b ρ g)) :
    ∀ᵐ r ∂radial K (b / √K) (CircleWord.reciprocal 0 (g - 2 * π) ρ), Bnk r.W := by
  have hp := prf_good (b := b) hK hρ hg
  have hc : -2 < (prf K b ρ g).c := by rw [prf_c hK]; exact hρ
  have h1 := bnk_rad hp hc h
  have hl := marked_legal hp hc
  have hb : (CircleWord.reciprocal 0 (g - 2 * π) ρ).legal := N28_2P3.one_legal hρ (by constructor <;> linarith [hg.1, hg.2])
  have e1 : drift (prf K b ρ g) = b / √K := by unfold drift prf; rw [neg_neg]
  rw [e1, show (prf K b ρ g).K = K from rfl, prf_word hK] at h1
  rw [prf_word hK] at hl
  exact drop_law (by linarith) hl hb h1

/-! ### The mark at the driver -/

/-- The mark with the weight `ρ` at the driver and three marks of weight zero. -/
def mk4 (ρ : ℝ) : CircleWord := ⟨0, [(0, 0, 0), (0, ρ, 0), (π, 0, 0), (fullTurn, 0, 0)]⟩

/-- The word with the mark only. -/
abbrev rc0 (ρ : ℝ) : CircleWord := CircleWord.reciprocal 0 (0 - 2 * π) ρ

theorem gap_mid4 (r : Radial) : r.gap (mk4 ρ) (1 : Fin 4) = fun t => r.V 1 t - r.W t := by
  funext t; show r.V 1 t + 2 * π * ((0 : ℤ) : ℝ) - r.W t = _; simp

theorem gap_drp4 (r : Radial) : (drp r).gap (rc0 ρ) (0 : Fin 1) = r.gap (mk4 ρ) (1 : Fin 4) := by
  rw [gap_mid4]
  funext t; show (r.V 1 t - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - r.W t = _; simp

theorem at_drp4 (r : Radial) (t : ℝ≥0) (x : ℝ) : ((drp r).atCut (rc0 ρ) t).atGap x = (r.atCut (mk4 ρ) t).atGap x := by
  rw [N33_1Fin.cut_atGap, N33_1Fin.cut_atGap]
  have e1 : (∑ i : (rc0 ρ).Idx, if (drp r).gap _ i t = x then (rc0 ρ).ρ i else 0) = if (drp r).gap (rc0 ρ) (0 : Fin 1) t = x then ρ else 0 := Fin.sum_univ_one _
  have e2 : (∑ i : (mk4 ρ).Idx, if r.gap (mk4 ρ) i t = x then (mk4 ρ).ρ i else 0) =
      (if r.gap (mk4 ρ) (0 : Fin 4) t = x then 0 else 0) + (if r.gap (mk4 ρ) (1 : Fin 4) t = x then ρ else 0) +
        (if r.gap (mk4 ρ) (2 : Fin 4) t = x then 0 else 0) + (if r.gap (mk4 ρ) (3 : Fin 4) t = x then 0 else 0) := Fin.sum_univ_four _
  rw [e1, e2, gap_drp4]; simp

theorem solves_four {r : Radial} {B : Angle} (h : r.solves q μ (mk4 ρ) B) : (drp r).solves q μ (rc0 ρ) B := by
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
    have h9 := h6.2 ((finCongr (N33_1Fin.cut_len r (mk4 ρ) t)).symm (1 : Fin 4))
    rw [N33_1Fin.cut_gap] at h9
    have h9' : r.gap (mk4 ρ) (1 : Fin 4) t ∈ Icc 0 (2 * π) := h9
    refine ⟨N33_1Fin.cut_ordered (fun i j hij => ?_) fun i => ?_, ?_, fun i => ?_, ?_⟩
    · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j; exact le_rfl
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [gap_drp4]; exact h9'
    · unfold CircleWord.killed
      rw [at_drp4, at_drp4]; exact h7
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      obtain ⟨a1, a2⟩ := h8 (1 : Fin 4)
      rw [gap_drp4]
      refine ⟨a1, ?_⟩
      show r.V 1 t - 2 * π = (0 - 2 * π) + _
      have a3 : r.V 1 t = 0 + cotInt (r.gap (mk4 ρ) (1 : Fin 4)) t := a2
      rw [a3]; ring
    · have e1 : (∑ i : (rc0 ρ).Idx, (rc0 ρ).ρ i * cotInt ((drp r).gap (rc0 ρ) i) t) = ρ * cotInt ((drp r).gap (rc0 ρ) (0 : Fin 1)) t := Fin.sum_univ_one _
      have e2 : (∑ i : (mk4 ρ).Idx, (mk4 ρ).ρ i * cotInt (r.gap (mk4 ρ) i) t) = 0 * cotInt (r.gap (mk4 ρ) (0 : Fin 4)) t +
          ρ * cotInt (r.gap (mk4 ρ) (1 : Fin 4)) t + 0 * cotInt (r.gap (mk4 ρ) (2 : Fin 4)) t + 0 * cotInt (r.gap (mk4 ρ) (3 : Fin 4)) t := Fin.sum_univ_four _
      rw [e1, gap_drp4]
      rw [e2] at h10
      show r.W t = 0 + _ + _ - _
      rw [h10]; show (0:ℝ) + _ + _ - _ = _; ring

theorem rc0_legal (hρ : -2 < ρ) : (rc0 ρ).legal := N28_2P3.one_legal hρ (by constructor <;> linarith [Real.pi_pos])

/-- **What holds for the driver with the three marks of weight zero holds without them** (ADAPTED COPY of `drop_law` of 72.0). -/
theorem drop_four (hq : 0 < q) (ha : (mk4 ρ).legal) (hρ : -2 < ρ) {Q : Angle → Prop} (h : ∀ᵐ r ∂radial q μ (mk4 ρ), Q r.W) : ∀ᵐ r ∂radial q μ (rc0 ρ), Q r.W := by
  have hb := rc0_legal hρ
  obtain ⟨P, hP, F, X, hs, hc, hL⟩ := exists_radialCode_experiment (μ := μ) hq ha.1 (N24_2Fin.not_killed_of_legal ha)
  have hY := meas_drp hs.2.1 hc
  have hlaw : RadialLaw q μ (rc0 ρ) (P.map fun x => drp (X x)) := by
    refine ⟨⟨PCode, inferInstance, P⟩, F, fun x => drp (X x), codeNoise, ⟨hP, hY, hs.2.2.1, fun t => ?_, hs.2.2.2.2.mono fun _ h => solves_four h⟩, hY.aemeasurable, rfl⟩
    show Measurable[F t] fun x => (drp (X x)).past t
    have e : (fun x => (drp (X x)).past t) = drpQ ∘ fun x => (X x).past t := funext fun x => past_drp _ _
    rw [e]; exact meas_drpQ.comp (hs.2.2.2.1 t)
  have hL' : radial q μ (rc0 ρ) = P.map fun x => drp (X x) := radialLaw_unique hq (N40_2Rep.radial_spec hq hb.1) hlaw
  let c : Radial → (ℚ → ℝ) := fun r s => r.W (s : ℝ).toNNReal
  have hcm : Measurable c := measurable_pi_iff.2 fun _ => LbFin.measurable_W_apply _
  rw [← hL] at h
  have h1 : ∀ᵐ x ∂P, ∀ W : Angle, Continuous W → (∀ s : ℚ, W (s : ℝ).toNNReal = c (drp (X x)) s) → Q W := by
    filter_upwards [ae_of_ae_map hs.2.1.aemeasurable h] with x hx W hW e
    have : W = (X x).W := by
      have := N72_0Fin.Vis.W_of_cd (r := ⟨W, 0, 0⟩) (r' := X x) hW (hc x).1 e; exact this
    rw [this]; exact hx
  have h2 := AeFactor.ae_map_of_ae (hcm.comp hY) (p := fun z => ∀ W : Angle, Continuous W → (∀ s : ℚ, W (s : ℝ).toNNReal = z s) → Q W) h1
  rw [← Measure.map_map hcm hY, ← hL'] at h2
  filter_upwards [ae_of_ae_map hcm.aemeasurable h2, N72_0Fin.Vis.all_gen (μ := μ) hq hb] with r h3 h4 using h3 r.W h4.cont fun _ => rfl

/-- The profile with the mark at the driver. -/
def prz (K b ρ : ℝ) : ConeProfile := ⟨K, (ρ + 2) * lam K, -b, ⟨[], [(0, ρ)]⟩, π⟩

theorem prz_c {K b : ℝ} (hK : 4 < K) : (prz K b ρ).c = ρ := prf_c (g := 0) (b := b) hK

theorem prz_tot {K b : ℝ} : (prz K b ρ).word.total .left = 0 ∧ (prz K b ρ).word.total .right = ρ := by
  refine ⟨rfl, ?_⟩
  have : (prz K b ρ).word.total .right = ∑ i : Fin 1, ([(0, ρ)] : Marks)[i].2 := rfl
  rw [this, Fin.sum_univ_one]; rfl

theorem prz_circ {K b : ℝ} (hK : 4 < K) : (prz K b ρ).circular = ⟨0, [(0, ρ, 0), (π, 0, 0)]⟩ := by
  unfold ConeProfile.circular
  rw [prz_tot.1, prz_tot.2, prz_c hK]; unfold prz; simp

theorem prz_word {K b : ℝ} (hK : 4 < K) : N72_2Fin.markedWord (prz K b ρ) = mk4 ρ := by
  unfold N72_2Fin.markedWord
  rw [prz_circ hK]
  unfold mk4
  simp

theorem prz_good {K b : ℝ} (hK : 4 < K) (hρ : -2 < ρ) : (prz K b ρ).good := by
  have hpi := Real.pi_pos
  refine ⟨hK, hpi, by show π < 2 * π; linarith, ?_, ?_, ?_, fun s t ht => ?_⟩
  · unfold Word.ordered InteractingSLE.IsOrderedForceWord prz
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i j _ => ?_, fun i => ?_⟩
    · obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j; exact le_rfl
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0; exact le_rfl
  · rintro s x ⟨b, hb⟩
    cases s with
    | left => exact absurd hb List.not_mem_nil
    | right =>
      have hx : x = 0 := by
        have : (x, b) ∈ ([(0, ρ)] : Marks) := hb
        rw [List.mem_singleton] at this; exact (Prod.ext_iff.1 this).1
      subst hx
      exact ⟨by show -(2 * π) < 0; linarith, by show 0 < 2 * π; linarith, by show 0 < π; exact hpi⟩
  · rw [prz_circ hK]
    have g0 : (⟨0, [(0, ρ, 0), (π, 0, 0)]⟩ : CircleWord).gap (0 : Fin 2) = 0 := by show (0:ℝ) + 2 * π * ((0 : ℤ) : ℝ) - 0 = 0; simp
    have g1 : (⟨0, [(0, ρ, 0), (π, 0, 0)]⟩ : CircleWord).gap (1 : Fin 2) = π := by show π + 2 * π * ((0 : ℤ) : ℝ) - 0 = π; simp
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have a : ∀ i j : Fin 2, i ≤ j → (⟨0, [(0, ρ, 0), (π, 0, 0)]⟩ : CircleWord).gap i ≤ (⟨0, [(0, ρ, 0), (π, 0, 0)]⟩ : CircleWord).gap j := by
        rw [Fin.forall_fin_two]
        refine ⟨Fin.forall_fin_two.2 ⟨fun _ => le_rfl, fun _ => ?_⟩, Fin.forall_fin_two.2 ⟨fun h => absurd h (by decide), fun _ => le_rfl⟩⟩
        rw [g0, g1]; exact hpi.le
      exact a i j hij
    · have a : ∀ i : Fin 2, (⟨0, [(0, ρ, 0), (π, 0, 0)]⟩ : CircleWord).gap i ∈ Icc 0 (2 * π) :=
        Fin.forall_fin_two.2 ⟨by rw [g0]; constructor <;> linarith, by rw [g1]; constructor <;> linarith⟩
      exact a i
  · rw [prz_c hK]
    cases s with
    | left =>
      have : (prz K b ρ).word.cum .left t = 0 := rfl
      rw [this]; exact ⟨by norm_num, by linarith⟩
    | right =>
      have e : (prz K b ρ).word.cum .right t = ∑ i : Fin 1, if |([(0, ρ)] : Marks)[i].1| ≤ t then ([(0, ρ)] : Marks)[i].2 else 0 := rfl
      have : (prz K b ρ).word.cum .right t = ρ := by
        rw [e, Fin.sum_univ_one]
        show (if |(0:ℝ)| ≤ t then ρ else 0) = ρ
        rw [abs_zero, ite_eq_left ht]
      rw [this]; exact ⟨hρ, by linarith⟩

/-- **The mark at the driver.** -/
theorem banks_zero {K : ℝ} (hK : 4 < K) (b : ℝ) (hρ : -2 < ρ) (h : Banked (prz K b ρ)) : ∀ᵐ r ∂radial K (b / √K) (.one 0 0 ρ), Bnk r.W := by
  have hK0 : 0 < K := by linarith
  have hp := prz_good (b := b) hK hρ
  have hc : -2 < (prz K b ρ).c := by rw [prz_c hK]; exact hρ
  have h1 := bnk_rad hp hc h
  have hl := marked_legal hp hc
  have e1 : drift (prz K b ρ) = b / √K := by unfold drift prz; rw [neg_neg]
  rw [e1, show (prz K b ρ).K = K from rfl, prz_word hK] at h1
  rw [prz_word hK] at hl
  have h2 := drop_four hK0 hl hρ h1
  have hd0 : ∀ i, (rc0 ρ).gap i = 0 := fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    show (0 - 2 * π) + 2 * π * ((1 : ℤ) : ℝ) - 0 = 0; push_cast; ring
  have ht : (rc0 ρ).total = ρ := N72_0Fin.Vis.one_total _ _ _
  have ho : N35_2Fin.ow (rc0 ρ) = .one 0 0 ρ := by unfold N35_2Fin.ow; rw [ht]; rfl
  have hc' : -2 < (rc0 ρ).total := by rw [ht]; exact hρ
  rw [N35_2Fin.radial_ow_map hK0 (rc0_legal hρ).1 hd0 hc', ho] at h2
  have h3 := N35_2Fin.ae_ow (b := b) (d := rc0 ρ) hK0 hc'
  rw [ho] at h3
  filter_upwards [ae_of_ae_map (N35_2Fin.measurable_fus _).aemeasurable h2, h3] with r a1 a2
  rwa [N35_2Fin.fus_eq _ a2.2] at a1

end IGBlueprint.Lib.N72_8Fin.Srt
