import IGBlueprint.Lib.N50_2FinGbk
import IGBlueprint.Lib.N50_2FinSnd
import IGBlueprint.Lib.N50_2FinLsp

/-!
# Node 50.2, `LaterStep`: the logarithmic coordinate at the target

`Zet d ζ`: `ζ` is a logarithm of the projection of the cover at the target, in the closed half-plane. `zet_of`: it exists. `Late`: a disk of the band over a
lens behind the common disk. `Lat`: the band and its map `Φ`, with one multiple `j` of the period for the walls, the lower disk and all the late lenses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (clH_half Gc)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff)
open IGBlueprint.Lib.N62_7Fin (up up_half up_ne)
open IGBlueprint.Lib.N29_5Fin (pk)
open IGBlueprint.Lib.N48_4Fin (exch_closure)

/-- A logarithm of the projection of the cover at the target. -/
structure Zet (d : Host) (ζ : ℂ → ℂ) : Prop where
  cont : ContinuousOn ζ (closure H \ {0})
  inj : InjOn ζ (closure H \ {0})
  diff : DifferentiableOn ℂ ζ H
  val : ∀ v ∈ closure H \ {0}, ovr d (pt v) = pt (Complex.exp (ζ v) + d.u)

/-- The logarithm from the lift of the chart. -/
def zt (Λ : ℂ → ℂ) (v : ℂ) : ℂ := Λ (-Complex.I * v⁻¹)

variable {d : Host} {F : SphereMap} {C : Chamber} {Λ : ℂ → ℂ} {j : ℤ}

theorem turn_re (v : ℂ) : (-Complex.I * v⁻¹).re = -(v.im / Complex.normSq v) := by
  simp [Complex.inv_im]; ring

theorem turn_Lh {v : ℂ} (hv : v ∈ closure H) : -Complex.I * v⁻¹ ∈ Lh := by
  show (-Complex.I * v⁻¹).re ≤ 0
  rw [turn_re, neg_nonpos]; exact div_nonneg (cl_iff.1 hv) (Complex.normSq_nonneg _)

theorem turn_ne {v : ℂ} (hv : v ∈ H) : v ≠ 0 := fun h => by rw [h] at hv; exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hv)

theorem turn_neg {v : ℂ} (hv : v ∈ H) : (-Complex.I * v⁻¹).re < 0 := by
  rw [turn_re, neg_lt_zero]; exact div_pos hv (Complex.normSq_pos.2 (turn_ne hv))

theorem up_turn {v : ℂ} (hv : v ≠ 0) : up (-Complex.I * v⁻¹) = pt v := by
  unfold up
  have h1 : -Complex.I * (-Complex.I * v⁻¹) = -v⁻¹ := by linear_combination v⁻¹ * Complex.I_mul_I
  rw [h1, N6_3.exchange_pt (neg_ne_zero.2 (inv_ne_zero hv)), inv_neg, inv_inv, neg_neg]

theorem turn_inj : Function.Injective fun v : ℂ => -Complex.I * v⁻¹ := fun _ _ e =>
  inv_injective (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) e)

theorem up_val {t : ℂ} (ht : t.re ≤ 0) (h : up t ≠ pole) : ∃ v ∈ closure H \ {0}, up t = pt v ∧ -Complex.I * v⁻¹ = t := by
  have h0 : t ≠ 0 := fun e => h (by rw [e]; exact N60_2Fin.up_zero)
  have hv0 : -Complex.I * t⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (inv_ne_zero h0)
  have e1 : -Complex.I * (-Complex.I * t⁻¹)⁻¹ = t := by
    rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero), one_mul]
  refine ⟨-Complex.I * t⁻¹, ⟨cl_iff.2 ?_, hv0⟩, ?_, e1⟩
  · have h1 : (-Complex.I * t⁻¹).im = -(t.re / Complex.normSq t) := by simp [Complex.inv_re]
    rw [h1, neg_nonneg]; exact div_nonpos_of_nonpos_of_nonneg ht (Complex.normSq_nonneg _)
  · rw [← up_turn hv0, e1]

/-- **The logarithm at the target.** -/
theorem zet_of (hc : d.clean) (S : Site d) (h : Lam (Mh d) Λ) : Zet d (zt Λ) where
  cont := h.cont.comp (continuousOn_const.mul (continuousOn_id.inv₀ fun _ hz => hz.2)) fun _ hz => turn_Lh hz.1
  inj := fun x hx y hy e => turn_inj (h.inj (turn_Lh hx.1) (turn_Lh hy.1) e)
  diff := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun v : ℂ => -Complex.I * v⁻¹) z := (differentiableAt_inv (turn_ne hz)).const_mul _
    exact (DifferentiableAt.comp z (g := Λ) (h.dif _ (turn_neg hz)) h1).differentiableWithinAt
  val := fun v hv => by
    have h1 := turn_Lh hv.1
    have h2 : Complex.exp (-Complex.I * v⁻¹) ∈ closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Complex.norm_exp]; exact Real.exp_le_one_iff.2 h1
    show d.inC (coverIn d.q (pt v)) = _
    rw [← up_turn hv.2, coverIn_up, Mh_eq hc S h2]
    unfold zt; rw [h.ex _ h1]

/-- The values of the map of the late band. -/
theorem lam_val (hc : d.clean) (S : Site d) (h : Lam (Mh d) Λ) (j : ℤ) {w : ℂ} (hw : Complex.exp w ∈ Mh d '' closedBall 0 1)
    (hn : lamMap h j (pt (pk w)) ≠ pole) : ∃ v ∈ closure H \ {0}, lamMap h j (pt (pk w)) = pt v ∧ zt Λ v = w + j * (2 * π * Complex.I) := by
  obtain ⟨h1, h2⟩ := h.ri_mem (over_img h (Mh_zero hc S) hw j)
  rw [lamMap_pk] at hn ⊢
  obtain ⟨v, hv, e1, e2⟩ := up_val h1 hn
  refine ⟨v, hv, e1, ?_⟩
  unfold zt; rw [e2, h2]

/-- **A disk of the band over a lens behind the common disk.** -/
structure Late (d : Host) (T : Chamber) (Φ : SphereMap) (ζ : ℂ → ℂ) (j : ℤ) (l : Lens) : Prop where
  wal : Lwa d l
  strip : StripChart (Φ ∘ l.chart) T.U T.leave T.enter
  lies : EqOn (ovr d ∘ (Φ ∘ l.chart)) (l.chartAt d.u) (closure half)
  val : ∀ z ∈ closure H, ∃ v ∈ closure H \ {0}, Φ (l.chart (pt z)) = pt v ∧ ζ v = unpack (l.chart (pt z)) + j * (2 * π * Complex.I)
  real : ∀ s : Side, ∀ x ∈ s.ray, l.chart (pt x) ∈ wallTo d s
  piece : T.piece (pth d) = (Gc d.K (low d l)).map (Φ ∘ l.chart ∘ exchange)

/-- **The band with its map.** -/
structure Lat (d : Host) (F : SphereMap) (C : Chamber) (Z : BankPair) (Φ : SphereMap) (ζ : ℂ → ℂ) (j : ℤ) : Prop where
  zet : Zet d ζ
  lft : Lft d C Φ
  off : ∀ s, ∀ p ∈ wallTo d s, Φ p ∈ closure C.U → p = d.V.entry
  wll : ∀ s, ∀ w, pt (pk w) ∈ wallTo d s → ∃ v ∈ closure H \ {0}, Φ (pt (pk w)) = pt v ∧ ζ v = w + j * (2 * π * Complex.I)
  com : ∀ z ∈ closure H, Rch F z ≠ 0 ∧ qV' d (exchange (pt z)) = pt (pk (unpack (qV' d (exchange (pt z))))) ∧
    ζ (Rch F z) = unpack (qV' d (exchange (pt z))) + j * (2 * π * Complex.I)
  late : ∀ T ∈ Z.disks, T.U ⊆ C.U ∨ ∃ l, Late d T Φ ζ j l

end IGBlueprint.Lib.N50_2Fin
