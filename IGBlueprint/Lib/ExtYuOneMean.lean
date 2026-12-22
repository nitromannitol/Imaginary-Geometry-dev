import IGBlueprint.Lib.ExtYuOneShift
import IGBlueprint.Lib.ExtYuShiftCut

/-!
# Means of side functionals along the Brownian path

`far_mean`, `near_mean`: the two limits of the weighted means of products of side ratios.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE.Sec2.Assembly2 (futC measurable_futC)
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM)
open IGBlueprint.Lib.N7_2Fin
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

/-- Products of side ratios. -/
def rat (l : List (ℝ × ℝ)) (c : Curve) : ℝ := (l.map fun q => sideRatio c q.1 q.2).prod

/-- Lists of ordered pairs of points. -/
def Prs (l : List (ℝ × ℝ)) : Prop := ∀ q ∈ l, 0 < q.1 ∧ q.1 < q.2

variable {n : ℕ} {p : Fin n → ℝ} {σ : Fin (n + 1) → ℝ} {k : ℝ} {μ : Measure CPath}
  {Y : CPath → Stage} {G : Set CPath}

theorem ae_free_r (hk : flowing k) (hp : Pos p) (hσ : ∀ j, 0 ≤ σ j) :
    ∀ᵐ c ∂chordal k (rW p σ), N3_2.Free c := by
  filter_upwards [N5_3Fin.legal_good (⟨hk.1, hk.2.le⟩ : ordinary k)
    (rW_legal hp fun j => show -2 < σ j by linarith [hσ j]), ae_disjoint hk hp hσ] with c h1 h2
  exact ⟨h1.1, h1.2, Set.disjoint_left.2 fun x hx hr =>
    Set.disjoint_left.1 h2 hx (mem_image_of_mem _ hr)⟩

theorem aem_rat {ν : Measure Curve} (h : ∀ᵐ c ∂ν, N3_2.Free c) {l : List (ℝ × ℝ)} (hl : Prs l) :
    AEMeasurable (rat l) ν := by
  induction l with
  | nil => exact aemeasurable_const (b := (1 : ℝ))
  | cons a l ih =>
    have h1 := hl a List.mem_cons_self
    have h2 := (ExtYuRatio.aem_ratio_free h h1.1 (h1.1.trans h1.2)).mul
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
    exact h2.congr (ae_of_all _ fun c => by simp [rat])

theorem aem_der (hk : flowing k) (hp : Pos p) (hσ : ∀ j, 0 ≤ σ j) (i : Fin n) :
    AEMeasurable (fun c => sideD c (p i)) (chordal k (rW p σ)) := by
  have h2 : ∀ j, -2 < σ j := fun j => by linarith [hσ j]
  have h3 : ((rS p hp).word (rV p hp σ)).legal := (rS p hp).legal (σ := rV p hp σ) (by
    intro s j; cases s
    · show (-2 : ℝ) < 0; norm_num
    · exact h2 j)
  have := aem_d (rS p hp) (σ := rV p hp σ) (⟨hk.1, hk.2.le⟩ : ordinary k) h3 (s := .right)
    (by rw [chordal_shape hk.1 hp h2]; exact ae_disjoint hk hp hσ) i
  rwa [chordal_shape hk.1 hp h2] at this

theorem Run.val_ae (h : Run μ k p σ Y G) (φ : Curve → ℝ) : val Y G φ =ᵐ[μ] fun f => φ (Y f).path := by
  filter_upwards [h.ae] with f hf using val_of hf

theorem Run.aem (h : Run μ k p σ Y G) (hk : 0 < k) (hl : (rW p σ).legal) {φ : Curve → ℝ}
    (hφ : AEMeasurable φ (chordal k (rW p σ))) : AEStronglyMeasurable (val Y G φ) μ := by
  have h1 := PathMeasurable.aemeasurable_path hk hl.1
  have h2 : chordal k (rW p σ) = μ.map fun f => (Y f).path := by
    unfold chordal
    rw [h.law] at h1 ⊢
    exact AEMeasurable.map_map_of_aemeasurable h1 h.meas.aemeasurable
  rw [h.law] at h1
  rw [h2] at hφ
  exact ((hφ.comp_aemeasurable (h1.comp_measurable h.meas)).congr (h.val_ae φ).symm).aestronglyMeasurable

theorem Run.mean_val (h : Run μ k p σ Y G) (hk : 0 < k) (hl : (rW p σ).legal) {φ : Curve → ℝ}
    (hφ : AEMeasurable φ (chordal k (rW p σ))) :
    ∫ c, φ c ∂chordal k (rW p σ) = ∫ f, val Y G φ f ∂μ := by
  rw [h.mean hk hl hφ]
  exact integral_congr_ae (h.val_ae φ).symm

theorem Run.val_rat (h : Run μ k p σ Y G) (l : List (ℝ × ℝ)) : val Y G (rat l) =ᵐ[μ]
    fun f => (l.map fun q => val Y G (fun c => sideRatio c q.1 q.2) f).prod := by
  filter_upwards [h.ae] with f hf
  rw [val_of hf]
  exact congrArg List.prod (List.map_congr_left fun q _ =>
    (val_of (Y := Y) (φ := fun c => sideRatio c q.1 q.2) hf).symm)

theorem Run.ratio_mem (h : Run μ k p σ Y G) {u v : ℝ} (hu : 0 < u) (huv : u < v) (f : CPath) :
    val Y G (fun c => sideRatio c u v) f ∈ Icc (0 : ℝ) 1 :=
  val_mem (fun f hf => (h.at_ f hf).ratio_mem hu huv) f

theorem Run.der_mem (h : Run μ k p σ Y G) {x : ℝ} (hx : 0 < x) (f : CPath) :
    val Y G (fun c => (sideD c x)⁻¹) f ∈ Icc (0 : ℝ) 1 :=
  val_mem (fun f hf => (h.at_ f hf).der_mem hx) f

theorem Run.rat_mem (h : Run μ k p σ Y G) {l : List (ℝ × ℝ)} (hl : Prs l) (f : CPath) :
    (l.map fun q => val Y G (fun c => sideRatio c q.1 q.2) f).prod ∈ Icc (0 : ℝ) 1 :=
  mem_prod fun q hq => h.ratio_mem (hl q hq).1 (hl q hq).2 f

theorem rpow_mem {x θ : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hθ : 0 ≤ θ) : x ^ θ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 hθ⟩

/-- The weighted product of side ratios. -/
def wr (x θ : ℝ) (l : List (ℝ × ℝ)) (c : Curve) : ℝ := (sideD c x)⁻¹ ^ θ * rat l c

theorem aem_wr {ν : Measure Curve} (h : ∀ᵐ c ∂ν, N3_2.Free c) {l : List (ℝ × ℝ)} (hl : Prs l) {x : ℝ}
    (hx : AEMeasurable (fun c => sideD c x) ν) (θ : ℝ) : AEMeasurable (wr x θ l) ν :=
  (hx.inv.pow_const θ).mul (aem_rat h hl)

theorem Run.val_wr (h : Run μ k p σ Y G) (x θ : ℝ) (l : List (ℝ × ℝ)) : val Y G (wr x θ l) =ᵐ[μ]
    fun f => val Y G (fun c => (sideD c x)⁻¹) f ^ θ *
      (l.map fun q => val Y G (fun c => sideRatio c q.1 q.2) f).prod := by
  filter_upwards [h.ae, h.val_rat l] with f hf h1
  rw [← h1, val_of hf, val_of hf, val_of hf]; rfl

variable {a b : ℝ}

theorem two_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (j : Fin 2) : 0 ≤ (![a, b] : Fin 2 → ℝ) j := by
  fin_cases j
  · exact ha
  · exact hb

theorem three_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (j : Fin 3) : 0 ≤ (![a, b, a] : Fin 3 → ℝ) j := by
  fin_cases j
  · exact ha
  · exact hb
  · exact ha

theorem legal_nn (hp : Pos p) (hσ : ∀ j, 0 ≤ σ j) : (rW p σ).legal :=
  rW_legal hp fun j => show -2 < σ j by linarith [hσ j]

/-- **The mark moving to infinity.** -/
theorem far_mean (hk : flowing k) (hcl : CloseS k μ) (hμ : IsBrownianReal canonBM μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {θ : ℝ} (hθ : 0 ≤ θ) {l : List (ℝ × ℝ)} (hl : Prs l) :
    Tendsto (fun m : ℕ => ∫ c, wr 1 θ l c ∂chordal k (rW (farP m) ![a, b, a])) atTop
      (𝓝 (∫ c, wr 1 θ l c ∂chordal k (rW ![1] ![a, b]))) := by
  have := bm_prob hμ
  obtain ⟨Y, G, hY⟩ := exists_run hμ hk oneP_pos (two_nn ha hb)
  choose Z H hZ using fun m => exists_run hμ hk (farP_pos m) (three_nn ha hb)
  have s1 := (far_der hcl hμ ha hY hZ).rpow hθ (fun m f => (hZ m).der_mem one_pos f)
    fun _ f => hY.der_mem one_pos f
  have s2 := Small.prod (μ := μ) (F := atTop) l
    (φ := fun q m => val (Z m) (H m) fun c => sideRatio c q.1 q.2)
    (ψ := fun q _ => val Y G fun c => sideRatio c q.1 q.2)
    (fun q hq => far_ratio hcl hμ ha hY hZ (hl q hq).1 (hl q hq).2)
    (fun q hq m f => (hZ m).ratio_mem (hl q hq).1 (hl q hq).2 f)
    fun q hq _ f => hY.ratio_mem (hl q hq).1 (hl q hq).2 f
  have s3 := s1.mul s2 (fun _ f => rpow_mem (hY.der_mem one_pos f) hθ) fun m f => (hZ m).rat_mem hl f
  have m1 : ∀ m, AEMeasurable (wr 1 θ l) (chordal k (rW (farP m) ![a, b, a])) := fun m =>
    aem_wr (ae_free_r hk (farP_pos m) (three_nn ha hb)) hl
      (aem_der hk (farP_pos m) (three_nn ha hb) (0 : Fin 2)) θ
  have m2 : AEMeasurable (wr 1 θ l) (chordal k (rW ![1] ![a, b])) :=
    aem_wr (ae_free_r hk oneP_pos (two_nn ha hb)) hl (aem_der hk oneP_pos (two_nn ha hb) (0 : Fin 1)) θ
  have l1 := fun m => legal_nn (farP_pos m) (three_nn ha hb)
  have l2 := legal_nn oneP_pos (two_nn ha hb)
  have s4 := s3.tendsto (fun m f => mem_mul (rpow_mem ((hZ m).der_mem one_pos f) hθ) ((hZ m).rat_mem hl f))
    (fun _ f => mem_mul (rpow_mem (hY.der_mem one_pos f) hθ) (hY.rat_mem hl f))
    (fun m => ((hZ m).aem hk.1 (l1 m) (m1 m)).congr ((hZ m).val_wr 1 θ l))
    fun _ => (hY.aem hk.1 l2 m2).congr (hY.val_wr 1 θ l)
  have e1 : ∀ m, ∫ c, wr 1 θ l c ∂chordal k (rW (farP m) ![a, b, a]) = _ := fun m =>
    ((hZ m).mean_val hk.1 (l1 m) (m1 m)).trans (integral_congr_ae ((hZ m).val_wr 1 θ l))
  have e2 : ∫ c, wr 1 θ l c ∂chordal k (rW ![1] ![a, b]) = _ :=
    (hY.mean_val hk.1 l2 m2).trans (integral_congr_ae (hY.val_wr 1 θ l))
  simp only [e1, e2]
  exact tendsto_sub_nhds_zero_iff.1 s4

end IGBlueprint.Lib.ExtYuOne
