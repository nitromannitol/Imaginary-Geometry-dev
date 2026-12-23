import IGBlueprint.Lib.N29_4FinCore
import IGBlueprint.Lib.N29_4FinMeasB
import InteractingSLE.Spec.Restart.ChartMeasLift

/-! # Node 29.4: regular and fair processes up to an exit time -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
open QuantumZipper (greenH)
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

/-- The process stopped at `S`, set to zero off `G`. -/
def St (G : Set Ω) (S : Ω → ℝ≥0) (f : Ω → ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G then f ω (min t (S ω)) else 0

structure Reg (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (G : Set Ω) (S : Ω → ℝ≥0)
    (f : Ω → ℝ≥0 → ℝ) : Prop where
  meas : ∀ t, Measurable[nullAugmented F P t] (St G S f t)
  cont : ∀ ω ∈ G, ContinuousOn (f ω) (Iic (S ω))
  bdd : ∃ C, ∀ ω ∈ G, ∀ s ≤ S ω, |f ω s| ≤ C

structure Fair (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (G : Set Ω) (S : Ω → ℝ≥0)
    (f : Ω → ℝ≥0 → ℝ) : Prop extends Reg P F G S f where
  fair : ∀ θ : Ω → ℝ≥0, ST (nullAugmented F P) θ → (∀ ω, θ ω ≤ S ω) →
    ∫ ω, f ω (θ ω) ∂P = ∫ ω, f ω 0 ∂P

section
variable {S : Ω → ℝ≥0} {f g : Ω → ℝ≥0 → ℝ}

theorem Reg.St_cont (h : Reg P F G S f) (ω : Ω) : Continuous (St G S f · ω) := by
  unfold St
  by_cases hω : ω ∈ G
  · simp only [hω, if_true]
    exact (h.cont ω hω).comp_continuous (continuous_id.min continuous_const) fun t => mem_Iic.2 (min_le_right _ _)
  · simp only [hω, if_false]; exact continuous_const

theorem Reg.St_bdd (h : Reg P F G S f) : ∃ C, 0 ≤ C ∧ ∀ ω t, |St G S f t ω| ≤ C := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨|C|, abs_nonneg _, fun ω t => ?_⟩
  unfold St
  split_ifs with hω
  · exact (hC ω hω _ (min_le_right _ _)).trans (le_abs_self C)
  · rw [abs_zero]; exact abs_nonneg _

theorem Reg.add (hf : Reg P F G S f) (hg : Reg P F G S g) : Reg P F G S fun ω t => f ω t + g ω t where
  meas t := by
    have e1 : St G S (fun ω t => f ω t + g ω t) t = fun ω => St G S f t ω + St G S g t ω := by
      funext ω; unfold St; split_ifs <;> simp
    rw [e1]; exact (hf.meas t).add (hg.meas t)
  cont ω hω := (hf.cont ω hω).add (hg.cont ω hω)
  bdd := by
    obtain ⟨C, hC⟩ := hf.bdd
    obtain ⟨D, hD⟩ := hg.bdd
    exact ⟨C + D, fun ω hω s hs => (abs_add_le _ _).trans (add_le_add (hC ω hω s hs) (hD ω hω s hs))⟩

theorem Reg.mul (hf : Reg P F G S f) (hg : Reg P F G S g) : Reg P F G S fun ω t => f ω t * g ω t where
  meas t := by
    have e1 : St G S (fun ω t => f ω t * g ω t) t = fun ω => St G S f t ω * St G S g t ω := by
      funext ω; unfold St; split_ifs <;> simp
    rw [e1]; exact (hf.meas t).mul (hg.meas t)
  cont ω hω := (hf.cont ω hω).mul (hg.cont ω hω)
  bdd := by
    obtain ⟨C, hC⟩ := hf.bdd
    obtain ⟨D, hD⟩ := hg.bdd
    refine ⟨C * D, fun ω hω s hs => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC ω hω s hs) (hD ω hω s hs) (abs_nonneg _) ((abs_nonneg _).trans (hC ω hω s hs))

theorem Reg.const (hG : ∀ t, MeasurableSet[nullAugmented F P t] G) (c : ℝ) :
    Reg P F G S fun _ _ => c where
  meas t := Measurable.ite (m := nullAugmented F P t) (hG t) measurable_const measurable_const
  cont _ _ := continuousOn_const
  bdd := ⟨|c|, fun _ _ _ _ => le_rfl⟩

theorem Reg.cmul (hf : Reg P F G S f) (c : ℝ) : Reg P F G S fun ω t => c * f ω t where
  meas t := by
    have e1 : St G S (fun ω t => c * f ω t) t = fun ω => c * St G S f t ω := by
      funext ω; unfold St; split_ifs <;> simp
    rw [e1]; exact (hf.meas t).const_mul c
  cont ω hω := continuousOn_const.mul (hf.cont ω hω)
  bdd := by
    obtain ⟨C, hC⟩ := hf.bdd
    exact ⟨|c| * C, fun ω hω s hs => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC ω hω s hs) (abs_nonneg _)⟩

theorem Reg.at (hf : Reg P F G S f) {θ : Ω → ℝ≥0} (hθ : ST (nullAugmented F P) θ) :
    Measurable fun ω => St G S f (θ ω) ω := by
  have h1 := isStronglyProgressive_of_rightContinuous (𝓕 := nullAugmented F P)
    (fun t => (hf.meas t).stronglyMeasurable) fun ω t => (hf.St_cont ω).continuousWithinAt
  have := (measurable_stoppedValue h1 hθ).mono hθ.measurableSpace_le le_rfl
  rwa [stopped_eq] at this

theorem St_eq (hω : ω ∈ G) {t : ℝ≥0} (ht : t ≤ S ω) : St G S f t ω = f ω t := by
  unfold St; rw [if_pos hω, min_eq_left ht]

theorem Reg.int (hG : ∀ᵐ ω ∂P, ω ∈ G) [IsFiniteMeasure P] (hf : Reg P F G S f) {θ : Ω → ℝ≥0}
    (hθ : ST (nullAugmented F P) θ) (hle : ∀ ω, θ ω ≤ S ω) : Integrable (fun ω => f ω (θ ω)) P := by
  obtain ⟨C, -, hC⟩ := hf.St_bdd
  have h1 : Integrable (fun ω => St G S f (θ ω) ω) P :=
    Integrable.of_bound (hf.at hθ).aestronglyMeasurable C (Eventually.of_forall fun ω => hC ω _)
  refine h1.congr ?_
  filter_upwards [hG] with ω hω
  exact St_eq hω (hle ω)

theorem st_zero : ST (nullAugmented F P) (fun _ => (0 : ℝ≥0)) := isStoppingTime_const _ 0

theorem Fair.add (hG : ∀ᵐ ω ∂P, ω ∈ G) [IsFiniteMeasure P] (hf : Fair P F G S f) (hg : Fair P F G S g) :
    Fair P F G S fun ω t => f ω t + g ω t :=
  { hf.toReg.add hg.toReg with
    fair := fun θ hθ hle => by
      rw [integral_add (hf.int hG hθ hle) (hg.int hG hθ hle),
        integral_add (hf.int hG st_zero fun ω => zero_le) (hg.int hG st_zero fun ω => zero_le),
        hf.fair θ hθ hle, hg.fair θ hθ hle] }

theorem Fair.cmul (hf : Fair P F G S f) (c : ℝ) : Fair P F G S fun ω t => c * f ω t :=
  { hf.toReg.cmul c with
    fair := fun θ hθ hle => by
      rw [integral_const_mul, integral_const_mul, hf.fair θ hθ hle] }

theorem Fair.const (hG : ∀ t, MeasurableSet[nullAugmented F P t] G) (c : ℝ) :
    Fair P F G S fun _ _ => c := { Reg.const hG c with fair := fun _ _ _ => rfl }

/-- Limits of fair processes. -/
theorem Fair.lim (hG : ∀ᵐ ω ∂P, ω ∈ G) [IsFiniteMeasure P] {f' : ℕ → Ω → ℝ≥0 → ℝ} {K : ℕ}
    (hf' : ∀ k ≥ K, Fair P F G S (f' k)) (hf : Reg P F G S f) {C : ℝ}
    (hb : ∀ k ≥ K, ∀ ω ∈ G, ∀ s ≤ S ω, |f' k ω s| ≤ C)
    (hl : ∀ ω ∈ G, ∀ s ≤ S ω, Tendsto (fun k => f' k ω s) atTop (𝓝 (f ω s))) : Fair P F G S f :=
  { hf with
    fair := fun θ hθ hle => by
      have key : ∀ θ : Ω → ℝ≥0, ST (nullAugmented F P) θ → (∀ ω, θ ω ≤ S ω) →
          Tendsto (fun k => ∫ ω, f' (k + K) ω (θ ω) ∂P) atTop (𝓝 (∫ ω, f ω (θ ω) ∂P)) := by
        intro θ hθ hle
        refine tendsto_integral_of_dominated_convergence (fun _ => C)
          (fun k => ((hf' (k + K) (Nat.le_add_left _ _)).int hG hθ hle).aestronglyMeasurable)
          (integrable_const _) (fun k => ?_) ?_
        · filter_upwards [hG] with ω hω
          exact hb _ (Nat.le_add_left _ _) ω hω _ (hle ω)
        · filter_upwards [hG] with ω hω
          exact (hl ω hω _ (hle ω)).comp (tendsto_add_atTop_nat K)
      refine tendsto_nhds_unique (key θ hθ hle) ?_
      simp only [fun k => (hf' (k + K) (Nat.le_add_left _ _)).fair θ hθ hle]
      exact key _ st_zero fun ω => zero_le }

/-- A fair process is a martingale along a nondecreasing family of stopping times. -/
theorem Fair.martT (hG : ∀ᵐ ω ∂P, ω ∈ G) [IsProbabilityMeasure P] (hf : Fair P F G S f)
    (hS : ST (nullAugmented F P) S) {ρ : ℝ≥0 → Ω → ℝ≥0} (hρ : ∀ u, ST (nullAugmented F P) (ρ u))
    (hmono : ∀ ω, Monotone fun u => ρ u ω) :
    Martingale (fun u ω => St G S f (ρ u ω) ω) (N1_1.tcFilt hρ hmono) P := by
  obtain ⟨C, -, hC⟩ := hf.St_bdd
  have h1 := mart_of_fair (P := P) (X := St G S f) hf.meas hf.St_cont hS (fun ω t _ => hC ω t)
    (c₀ := ∫ ω, f ω 0 ∂P) (fun θ hθ hle => by
      rw [← hf.fair θ hθ hle]
      refine integral_congr_ae ?_
      filter_upwards [hG] with ω hω
      exact St_eq hω (hle ω)) hρ hmono
  convert h1 using 1
  funext u ω
  unfold St
  rw [min_assoc, min_self]

theorem Fair.mart (hG : ∀ᵐ ω ∂P, ω ∈ G) [IsProbabilityMeasure P] (hf : Fair P F G S f)
    (hS : ST (nullAugmented F P) S) : Martingale (St G S f) (nullAugmented F P) P := by
  have h1 := hf.martT hG hS (ρ := fun u _ => u) (fun u => isStoppingTime_const _ u) fun _ _ _ h => h
  have e1 : N1_1.tcFilt (𝓖 := nullAugmented F P) (τ := fun u _ => u)
      (fun u => isStoppingTime_const _ u) (fun _ _ _ h => h) = nullAugmented F P := by
    ext u A
    exact iff_of_eq (congrArg (fun m : MeasurableSpace Ω => MeasurableSet[m] A)
      (IsStoppingTime.measurableSpace_const (nullAugmented F P) u))
  rw [e1] at h1
  exact h1

end

/-! ### The basic processes are regular -/

section
variable (h : Pre P F X w G Wb e) (hw : w.legal)
include h

theorem Pre.ηm' (t : ℝ≥0) : ∀ s ≤ t, Measurable[nullAugmented F P t] fun ω => (X ω).η s := fun s hs =>
  (h.ηm s).mono ((le_nullAugmented F P s).trans ((nullAugmented F P).mono hs)) le_rfl

theorem Pre.mGf (t : ℝ≥0) (z : ℂ) : Measurable[nullAugmented F P t]
    fun ω => if ω ∈ G ∧ z ∈ QH \ Kf (X ω) t then Gf (X ω) t z else 0 :=
  @measurable_Gf Ω (nullAugmented F P t) X G t (h.Gt t) h.val (h.ηm' t) z

theorem Pre.mLf (t : ℝ≥0) (z : ℂ) : Measurable[nullAugmented F P t]
    fun ω => if ω ∈ G ∧ z ∈ QH \ Kf (X ω) t then Lf (X ω) t z else 0 := by
  have h1 := @measurable_indicator_canonDerivLog Ω (nullAugmented F P t) _
    (@hitMeas Ω (nullAugmented F P t) X G t (h.Gt t) h.val (h.ηm' t))
    (Tr_compact h.val) (Tr_conn h.val) z
  have h2 := h1.indicator (h.Gt t)
  convert h2 using 1
  funext ω
  by_cases hω : ω ∈ G
  · simp only [indicator, hω, if_true, true_and, Tr, mem_ofPred_eq]; rfl
  · simp [hω]

theorem Pre.mcap (t : ℝ≥0) : Measurable[nullAugmented F P t]
    fun ω => if ω ∈ G then ((X ω).cap t : ℝ) else 0 :=
  @measurable_cap Ω (nullAugmented F P t) X G t (h.Gt t) h.val (h.ηm' t)

theorem Pre.medge (t : ℝ≥0) (s : Side) : Measurable[nullAugmented F P t]
    fun ω => if ω ∈ G then (X ω).edge s t else 0 :=
  @measurable_edge Ω (nullAugmented F P t) X G t (h.Gt t) h.val (h.ηm' t) s

include hw in
theorem Pre.mVV (t : ℝ≥0) (i : Ix w) : Measurable[nullAugmented F P t]
    fun ω => if ω ∈ G then VV (X ω) w t i else 0 :=
  @measurable_mark Ω (nullAugmented F P t) X G t (h.Gt t) h.val (h.ηm' t) (sd w i) _ (sign_xx hw i)

include hw in
/-- The extra mass, observed from positive capacity. -/
theorem Pre.me (t : ℝ≥0) : Measurable[nullAugmented F P t]
    fun ω => if ω ∈ G ∧ 0 < (X ω).cap t then e ω else 0 := by
  have h1 : Measurable[nullAugmented F P t] fun ω =>
      if 0 < (if ω ∈ G then ((X ω).cap t : ℝ) else 0) then
        (2 * ((if ω ∈ G then Al X w Wb e ω t else 0) - (if ω ∈ G then Wb ω t else 0)) -
          ∑ i, rr w i * (if ω ∈ G then VV (X ω) w t i else 0)) /
          ((if ω ∈ G then (X ω).edge .right t else 0) - (if ω ∈ G then (X ω).edge .left t else 0))
      else 0 := by
    refine Measurable.ite (m := nullAugmented F P t)
      (measurableSet_lt (measurable_const) (h.mcap t)) ?_ measurable_const
    refine Measurable.div ((((h.Aa t).sub (h.Wa t)).const_mul 2).sub ?_)
      ((h.medge t .right).sub (h.medge t .left))
    exact Finset.measurable_sum (m := nullAugmented F P t) _ fun i _ => (h.mVV hw t i).const_mul _
  convert h1 using 1
  funext ω
  by_cases hω : ω ∈ G
  · simp only [hω, true_and, if_true, NNReal.coe_pos]
    split_ifs with hc
    · have := (n29_3 _ (h.val ω hω)).2.2.2.2.2.2.1 t hc
      rw [eq_div_iff (by linarith)]
      unfold Al Ap AA; ring
    · rfl
  · simp [hω]

include hw in
theorem Pre.bdM (hM : A0 w ≤ M) (hω : ω ∈ G) : ∀ s ≤ Sg X w G Wb e M ω, ‖(X ω).η s‖ ≤ M :=
  fun _ hs => (h.bd hw hω hM hs).1

include hw in
theorem Pre.regA (hM : A0 w ≤ M) : Reg P F G (Sg X w G Wb e M) (Al X w Wb e) where
  meas := measurable_stopped_of_agree (𝓖 := nullAugmented F P)
    (K := fun s ω => if ω ∈ G then Al X w Wb e ω s else 0) (X := fun s ω => Al X w Wb e ω s)
    (h.Sst hw M) h.Aa (h.Gt 0) 0 (fun ω hω s _ => if_pos hω) fun ω hω => (h.Ac hw hω).continuousOn
  cont ω hω := (h.Ac hw hω).continuousOn
  bdd := ⟨M, fun ω hω s hs => (h.bd hw hω hM hs).2⟩

include hw in
theorem Pre.regW (hM : A0 w ≤ M) : Reg P F G (Sg X w G Wb e M) Wb where
  meas := measurable_stopped_of_agree (𝓖 := nullAugmented F P)
    (K := fun s ω => if ω ∈ G then Wb ω s else 0) (X := fun s ω => Wb ω s)
    (h.Sst hw M) h.Wa (h.Gt 0) 0 (fun ω hω s _ => if_pos hω) fun ω hω => (h.Wc ω hω).continuousOn
  cont ω hω := (h.Wc ω hω).continuousOn
  bdd := ⟨6 * M, fun ω hω s hs => W_le (h.val ω hω) ((A0_ge w).trans hM)
    (fun r hr => h.bdM hw hM hω r (hr.trans hs)) (h.Wi ω hω s)⟩

include hw in
theorem Pre.regC (hM : A0 w ≤ M) : Reg P F G (Sg X w G Wb e M) (fun ω s => ((X ω).cap s : ℝ)) where
  meas := measurable_stopped_of_agree (𝓖 := nullAugmented F P)
    (K := fun s ω => if ω ∈ G then ((X ω).cap s : ℝ) else 0) (X := fun s ω => ((X ω).cap s : ℝ))
    (h.Sst hw M) h.mcap (h.Gt 0) 0 (fun ω hω s _ => if_pos hω)
    fun ω hω => (NNReal.continuous_coe.comp (cap_cont (h.val ω hω))).continuousOn
  cont ω hω := (NNReal.continuous_coe.comp (cap_cont (h.val ω hω))).continuousOn
  bdd := ⟨M ^ 2, fun ω hω s hs => by
    have h1 := two_cap_le (h.val ω hω) (by linarith [A0_ge w] : 0 < M)
      (fun r hr => h.bdM hw hM hω r (hr.trans hs))
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    linarith [NNReal.coe_nonneg ((X ω).cap s)]⟩

include hw in
theorem Pre.regE (hM : A0 w ≤ M) (s : Side) : Reg P F G (Sg X w G Wb e M) (fun ω => (X ω).edge s) where
  meas := measurable_stopped_of_agree (𝓖 := nullAugmented F P)
    (K := fun r ω => if ω ∈ G then (X ω).edge s r else 0) (X := fun r ω => (X ω).edge s r)
    (h.Sst hw M) (fun r => h.medge r s) (h.Gt 0) 0 (fun ω hω s _ => if_pos hω)
    fun ω hω => (edge_cont (h.val ω hω) s).continuousOn
  cont ω hω := (edge_cont (h.val ω hω) s).continuousOn
  bdd := ⟨6 * M, fun ω hω r hr => edge_le (h.val ω hω) (by linarith [A0_ge w])
    (fun r' hr' => h.bdM hw hM hω r' (hr'.trans hr))⟩

include hw in
theorem Pre.regV (hM : A0 w ≤ M) (i : Ix w) :
    Reg P F G (Sg X w G Wb e M) (fun ω s => VV (X ω) w s i) where
  meas := measurable_stopped_of_agree (𝓖 := nullAugmented F P)
    (K := fun r ω => if ω ∈ G then VV (X ω) w r i else 0) (X := fun r ω => VV (X ω) w r i)
    (h.Sst hw M) (fun r => h.mVV hw r i) (h.Gt 0) 0 (fun ω hω s _ => if_pos hω)
    fun ω hω => (VV_cont (h.val ω hω) hw i).continuousOn
  cont ω hω := (VV_cont (h.val ω hω) hw i).continuousOn
  bdd := ⟨UU w M, fun ω hω r hr => VV_le (h.val ω hω) hw ((A0_ge w).trans hM)
    (fun r' hr' => h.bdM hw hM hω r' (hr'.trans hr)) i⟩

theorem Pre.mem_high (hω : ω ∈ G) {s : ℝ≥0} (hM1 : 1 ≤ M) (hb : ∀ r ≤ s, ‖(X ω).η r‖ ≤ M) {z : ℂ}
    (hz : 50 * M ≤ z.im) : z ∈ QH \ Kf (X ω) s :=
  mem_ext (by linarith) hb (by linarith) (by linarith [im_le_norm (z := z)])

include hw in
theorem Pre.regG (hM : A0 w ≤ M) {z : ℂ} (hz : 50 * M ≤ z.im) :
    Reg P F G (Sg X w G Wb e M) (fun ω s => (Gf (X ω) s z).im) ∧
    Reg P F G (Sg X w G Wb e M) (fun ω s => (Gf (X ω) s z).re) := by
  have hM1 := (A0_ge w).trans hM
  have hco : ∀ ω ∈ G, ContinuousOn (fun s => Gf (X ω) s z) (Iic (Sg X w G Wb e M ω)) := fun ω hω =>
    Gf_cont (h.val ω hω) hM1 (h.bdM hw hM hω) hz
  have hbd : ∀ ω ∈ G, ∀ s ≤ Sg X w G Wb e M ω, ‖Gf (X ω) s z‖ ≤ ‖z‖ + M := fun ω hω s hs => by
    have := far_sub (h.val ω hω) (by linarith : 0 < M) (fun r hr => h.bdM hw hM hω r (hr.trans hs))
      (z := z) (by linarith) (by linarith [im_le_norm (z := z)])
    calc _ = ‖z + (Gf (X ω) s z - z)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  have hagr : ∀ ω ∈ G, ∀ s ≤ Sg X w G Wb e M ω,
      (if ω ∈ G ∧ z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0) = Gf (X ω) s z := fun ω hω s hs =>
    if_pos ⟨hω, h.mem_high hω hM1 (fun r hr => h.bdM hw hM hω r (hr.trans hs)) hz⟩
  refine ⟨⟨?_, fun ω hω => Complex.continuous_im.comp_continuousOn (hco ω hω), ‖z‖ + M,
    fun ω hω s hs => (Complex.abs_im_le_norm _).trans (hbd ω hω s hs)⟩,
    ⟨?_, fun ω hω => Complex.continuous_re.comp_continuousOn (hco ω hω), ‖z‖ + M,
    fun ω hω s hs => (Complex.abs_re_le_norm _).trans (hbd ω hω s hs)⟩⟩
  · exact measurable_stopped_of_agree (𝓖 := nullAugmented F P)
      (K := fun s ω => (if ω ∈ G ∧ z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0 : ℂ).im)
      (X := fun s ω => (Gf (X ω) s z).im)
      (h.Sst hw M) (fun s => Complex.measurable_im.comp (h.mGf s z)) (h.Gt 0) 0
      (fun ω hω s hs => by rw [hagr ω hω s hs]) fun ω hω =>
        Complex.continuous_im.comp_continuousOn (hco ω hω)
  · exact measurable_stopped_of_agree (𝓖 := nullAugmented F P)
      (K := fun s ω => (if ω ∈ G ∧ z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0 : ℂ).re)
      (X := fun s ω => (Gf (X ω) s z).re)
      (h.Sst hw M) (fun s => Complex.measurable_re.comp (h.mGf s z)) (h.Gt 0) 0
      (fun ω hω s hs => by rw [hagr ω hω s hs]) fun ω hω =>
        Complex.continuous_re.comp_continuousOn (hco ω hω)

include hw in
theorem Pre.regN (hq : 0 < q) (hM : A0 w ≤ M) {z : ℂ} (hz : 50 * M ≤ z.im) :
    Reg P F G (Sg X w G Wb e M) (fun ω s => Nz (X ω) q w b s (Wb ω s) (e ω) z) := by
  have hM1 := (A0_ge w).trans hM
  have hco : ∀ ω ∈ G, ContinuousOn (fun s => Nz (X ω) q w b s (Wb ω s) (e ω) z)
      (Iic (Sg X w G Wb e M ω)) := fun ω hω =>
    Nz_cont (h.val ω hω) hw hM1 (h.bdM hw hM hω) hz (h.Wc ω hω) _
  refine ⟨?_, hco, CN q w b M, fun ω hω s hs => h.NzB hw hq hω hM hs hz⟩
  refine measurable_stopped_of_agree (𝓖 := nullAugmented F P) (K := fun s ω =>
    NN b (cc q) (chi q) (rr w) (if ω ∈ G ∧ z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0)
      (if ω ∈ G then Wb ω s else 0) (fun i => if ω ∈ G then VV (X ω) w s i else 0)
      (if ω ∈ G ∧ 0 < (X ω).cap s then e ω else 0) (if ω ∈ G then (X ω).edge .left s else 0)
      (if ω ∈ G then (X ω).edge .right s else 0)
      (if ω ∈ G ∧ z ∈ QH \ Kf (X ω) s then Lf (X ω) s z else 0 : ℂ).im)
    (X := fun s ω => Nz (X ω) q w b s (Wb ω s) (e ω) z)
    (h.Sst hw M) (fun s => ?_) (h.Gt 0) 0 (fun ω hω s hs => ?_) hco
  · have harg : ∀ {u : Ω → ℝ}, Measurable[nullAugmented F P s] u → Measurable[nullAugmented F P s]
        fun ω => Complex.arg ((if ω ∈ G ∧ z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0) - u ω) :=
      fun {u} hu => Complex.measurable_arg.comp ((h.mGf s z).sub (Complex.measurable_ofReal.comp hu))
    unfold NN
    refine (measurable_const.sub (measurable_const.mul ?_)).sub
      (measurable_const.mul (Complex.measurable_im.comp (h.mLf s z)))
    refine ((measurable_const.mul (harg (h.Wa s))).add ?_).add
      ((h.me hw s).mul ((harg (h.medge s .right)).sub (harg (h.medge s .left))))
    exact Finset.measurable_sum (m := nullAugmented F P s) _ fun i _ =>
      measurable_const.mul (harg (h.mVV hw s i))
  · have hmem := h.mem_high hω hM1 (fun r hr => h.bdM hw hM hω r (hr.trans hs)) hz
    simp only [hω, hmem, true_and, if_true]
    split_ifs with hc
    · rfl
    · exact Nz_flat (h.val ω hω) (le_antisymm (not_lt.1 hc) zero_le) _ _

end

end IGBlueprint.Lib.N29_4Fin
