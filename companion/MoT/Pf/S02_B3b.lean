import MoT.Pf.S02_B3bK
import MoT.Pf.S02_B3a
import MoT.Pf.S02_B4a

/-!
# 2.B3, second half: the closed range of the stable subordinator

`t > 0` is a.s. not in the closed range; the next point after `t` is the value at the passage time, and what comes after it is a
copy independent of the past; and `E e^{-s D*(ξ)} = 1 - (s/(s+lam))^β` for `ξ` exponential of rate `lam`.
The core is in `S02_B3bK` and here, for a general measurable process; the statements for the Poisson sum are at the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter MoT.Lev MoT.Pf.S02_B3
open scoped NNReal ENNReal Topology

namespace MoT.Pf.S02_B3b

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} {T : ℝ≥0 → Ω → ℝ≥0}

/-! ## Restart at the passage time -/

/-- The value of the process at a random time, as a measurable function. -/
def Tat (T : ℝ≥0 → Ω → ℝ≥0) (s : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 := liminf (fun m => T (up m (s ω)) ω) atTop

theorem meas_Tat (h : Sub β P T) {s : Ω → ℝ≥0} (hs : Measurable s) : Measurable (Tat T s) := by
  refine Measurable.liminf fun m => ?_
  exact meas_at h (K := fun ω => ⌊s ω * 2 ^ m⌋₊) (Nat.measurable_floor.comp (hs.mul_const _))
    fun k => ((k : ℝ≥0) + 1) * hh m

theorem Path.tendsto_up {x : ℝ≥0 → ℝ≥0} (hx : Path x) (v : ℝ≥0) : Tendsto (fun n => x (up n v)) atTop (𝓝 (x v)) :=
  hx.tendsto (fun n => (lt_up n v).le) (tendsto_of_between (fun n => (lt_up n v).le) (fun n => up_le n v))

theorem eventually_up_lt {s a : ℝ≥0} (h : s < a) : ∀ᶠ m in atTop, up m s < a :=
  (tendsto_of_between (fun n => (lt_up n s).le) (fun n => up_le n s)).eventually_lt_const h

theorem Tat_eq {ω : Ω} (hx : Path fun v => T v ω) (s : Ω → ℝ≥0) : Tat T s ω = T (s ω) ω :=
  (hx.tendsto_up (s ω)).liminf_eq

/-- What happens up to the passage time: the time and the stopped path. -/
def VV (T : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : Option ℝ≥0 → ℝ≥0 :=
  fun o => o.elim (Lm T t ω) fun u => Tat T (fun ω => min u (Lm T t ω)) ω

/-- What happens after the passage time. -/
def WW (T : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ≥0 :=
  fun u => Tat T (fun ω => Lm T t ω + u) ω - Tat T (Lm T t) ω

def Wn (T : ℝ≥0 → Ω → ℝ≥0) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 → ℝ≥0 :=
  fun u => T (((fl T t n ω : ℝ≥0) + 1) * hh n + u) ω - T (((fl T t n ω : ℝ≥0) + 1) * hh n) ω

theorem meas_VV (h : Sub β P T) (t : ℝ≥0) : Measurable (VV T t) := by
  refine Measurable.of_eval fun o => ?_
  cases o with
  | none => exact meas_Lm h t
  | some u => exact meas_Tat h (measurable_const.min (meas_Lm h t))

theorem meas_WW (h : Sub β P T) (t : ℝ≥0) : Measurable (WW T t) :=
  Measurable.of_eval fun u => (meas_Tat h ((meas_Lm h t).add_const u)).sub (meas_Tat h (meas_Lm h t))

def past (T : ℝ≥0 → Ω → ℝ≥0) (a : ℝ≥0) (ω : Ω) : Iic a → ℝ≥0 := fun r => T r ω

def Lam (t a : ℝ≥0) (y : Iic a → ℝ≥0) : ℝ≥0 :=
  (⨅ p : ℕ × ℕ, if h : dd p ≤ a then (if t < y ⟨dd p, h⟩ then (dd p : ℝ≥0∞) else ⊤) else ⊤).toNNReal

def Hy (t a : ℝ≥0) (y : Iic a → ℝ≥0) : Option ℝ≥0 → ℝ≥0 :=
  fun o => o.elim (Lam t a y) fun u =>
    liminf (fun m => y ⟨min (up m (min u (Lam t a y))) a, mem_Iic.2 (min_le_right _ _)⟩) atTop

def Ay (t a : ℝ≥0) (y : Iic a → ℝ≥0) : Prop := ∃ p : ℕ × ℕ, ∃ h : dd p < a, t < y ⟨dd p, h.le⟩

theorem meas_Lam (t a : ℝ≥0) : Measurable (Lam t a) := by
  refine Measurable.ennreal_toNNReal (Measurable.iInf fun p => ?_)
  by_cases h : dd p ≤ a
  · simp only [dif_pos h]
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const
      measurable_const
  · simp only [dif_neg h]
    exact measurable_const

theorem meas_Hy (t a : ℝ≥0) : Measurable (Hy t a) := by
  refine Measurable.of_eval fun o => ?_
  cases o with
  | none => exact meas_Lam t a
  | some u =>
    refine Measurable.liminf fun m => ?_
    have h1 : Measurable fun q : ℕ × (Iic a → ℝ≥0) => q.2 ⟨min (((q.1 : ℝ≥0) + 1) * hh m) a, mem_Iic.2 (min_le_right _ _)⟩ :=
      measurable_from_prod_countable_right fun k => measurable_pi_apply (⟨min (((k : ℝ≥0) + 1) * hh m) a,
        mem_Iic.2 (min_le_right _ _)⟩ : Iic a)
    exact h1.comp ((Nat.measurable_floor.comp
      ((measurable_const.min (meas_Lam t a)).mul_const _)).prodMk measurable_id)

theorem meas_Ay (t a : ℝ≥0) : MeasurableSet {y : Iic a → ℝ≥0 | Ay t a y} := by
  have : {y : Iic a → ℝ≥0 | Ay t a y} = ⋃ p : ℕ × ℕ, ⋃ h : dd p < a, {y | t < y ⟨dd p, h.le⟩} := by
    ext y; simp [Ay]
  rw [this]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun h =>
    measurableSet_lt measurable_const (measurable_pi_apply _)

theorem past_spec {ω : Ω} (hx : Path fun v => T v ω) (t a : ℝ≥0) :
    (Ay t a (past T a ω) ↔ Lm T t ω < a) ∧ (Lm T t ω < a → Hy t a (past T a ω) = VV T t ω) := by
  have hLm := Lm_eq hx t
  set L := invR (fun v => T v ω) t with hL
  have hbig : ∀ m, t < T (dd (⌊L * 2 ^ m⌋₊ + 1, m)) ω := fun m => by
    rw [← up_eq]; exact invR_lt hx (lt_up m L)
  refine ⟨?_, fun hLa => ?_⟩
  · rw [hLm]
    constructor
    · rintro ⟨p, hp, h⟩
      exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) h) hp
    · intro hLa
      obtain ⟨m, hm⟩ := (eventually_up_lt hLa).exists
      rw [up_eq] at hm
      exact ⟨_, hm, hbig m⟩
  · rw [hLm] at hLa
    have hLam : Lam t a (past T a ω) = L := by
      have : (⨅ p : ℕ × ℕ, if h : dd p ≤ a then (if t < past T a ω ⟨dd p, h⟩ then (dd p : ℝ≥0∞) else ⊤)
          else ⊤) = (L : ℝ≥0∞) := by
        refine le_antisymm ?_ (le_iInf fun p => ?_)
        · have hlim : Tendsto (fun n => (up n L : ℝ≥0∞)) atTop (𝓝 (L : ℝ≥0∞)) :=
            ENNReal.tendsto_coe.2 (tendsto_of_between (fun n => (lt_up n L).le) (fun n => up_le n L))
          refine ge_of_tendsto hlim ?_
          filter_upwards [eventually_up_lt hLa] with m hm
          rw [up_eq] at hm ⊢
          refine iInf_le_of_le (⌊L * 2 ^ m⌋₊ + 1, m) ?_
          rw [dif_pos hm.le]
          exact le_of_eq (if_pos (hbig m))
        · split_ifs with h1 h2
          · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) h2)
          · exact le_top
          · exact le_top
      rw [Lam, this, ENNReal.toNNReal_coe]
    funext o
    cases o with
    | none => exact hLam.trans hLm.symm
    | some u =>
      show liminf (fun m => past T a ω ⟨min (up m (min u (Lam t a (past T a ω)))) a, mem_Iic.2 (min_le_right _ _)⟩) atTop
        = Tat T (fun ω => min u (Lm T t ω)) ω
      rw [Tat_eq hx, hLam, hLm]
      have hs : min u L < a := lt_of_le_of_lt (min_le_right _ _) hLa
      refine ((hx.tendsto_up (min u L)).congr' ?_).liminf_eq
      filter_upwards [eventually_up_lt hs] with m hm
      simp only [past, min_eq_left hm.le]

theorem fl_eq_iff (t : ℝ≥0) (n k : ℕ) (ω : Ω) :
    fl T t n ω = k ↔ Lm T t ω < ((k : ℝ≥0) + 1) * hh n ∧ (k : ℝ≥0) * hh n ≤ Lm T t ω := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  rw [fl, Nat.floor_eq_iff zero_le, hh, ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ h2, lt_div_iff₀ h2]
  exact and_comm

theorem level (h : Sub β P T) (t : ℝ≥0) (n : ℕ) (J : Finset ℝ≥0) {B : Set (Option ℝ≥0 → ℝ≥0)}
    (hB : MeasurableSet B) {C : Set (J → ℝ≥0)} (hC : MeasurableSet C) :
    P (VV T t ⁻¹' B ∩ (fun ω (j : J) => Wn T t n ω j) ⁻¹' C)
      = P (VV T t ⁻¹' B) * P ((fun ω (j : J) => T j ω) ⁻¹' C) := by
  set E := VV T t ⁻¹' B with hE
  have mE : MeasurableSet E := meas_VV h t hB
  have mWn : Measurable fun ω (j : J) => Wn T t n ω j := Measurable.of_eval fun j =>
    (meas_at h (meas_fl h t n) fun k => ((k : ℝ≥0) + 1) * hh n + j).sub
      (meas_at h (meas_fl h t n) fun k => ((k : ℝ≥0) + 1) * hh n)
  have dec : ∀ X : Set Ω, MeasurableSet X → P X = ∑' k, P (X ∩ fl T t n ⁻¹' {k}) := fun X hX => by
    rw [← measure_iUnion]
    · congr 1
      ext ω
      simp
    · exact fun i j hij => disjoint_left.2 fun ω hi hj => hij (hi.2.symm.trans hj.2)
    · exact fun k => hX.inter (meas_fl h t n (measurableSet_singleton k))
  rw [dec (E ∩ (fun ω (j : J) => Wn T t n ω j) ⁻¹' C) (mE.inter (mWn hC)), dec E mE, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  set a : ℝ≥0 := ((k : ℝ≥0) + 1) * hh n with ha
  set D : Set (Iic a → ℝ≥0) := {y | Ay t a y} ∩ ({y | (k : ℝ≥0) * hh n ≤ Lam t a y} ∩ Hy t a ⁻¹' B) with hD
  have mD : MeasurableSet D :=
    (meas_Ay t a).inter ((measurableSet_le measurable_const (meas_Lam t a)).inter (meas_Hy t a hB))
  set C' : Set (ℝ≥0 → ℝ) := (fun z (j : J) => (z j).toNNReal) ⁻¹' C with hC'
  have mC' : MeasurableSet C' :=
    (Measurable.of_eval fun j : J => (measurable_pi_apply (j : ℝ≥0)).real_toNNReal) hC
  have e1 : (E ∩ fl T t n ⁻¹' {k} : Set Ω) =ᵐ[P] (past T a ⁻¹' D) := by
    filter_upwards [ae_path h] with ω hω
    obtain ⟨h1, h2⟩ := past_spec hω t a
    refine propext ?_
    show (VV T t ω ∈ B ∧ fl T t n ω = k) ↔
      (Ay t a (past T a ω) ∧ (k : ℝ≥0) * hh n ≤ Lam t a (past T a ω) ∧ Hy t a (past T a ω) ∈ B)
    rw [fl_eq_iff, h1]
    constructor
    · rintro ⟨hb, hl, hk⟩
      have e := h2 hl
      have e0 : Lam t a (past T a ω) = Lm T t ω := congrFun e none
      exact ⟨hl, e0 ▸ hk, e ▸ hb⟩
    · rintro ⟨hl, hk, hb⟩
      have e := h2 hl
      have e0 : Lam t a (past T a ω) = Lm T t ω := congrFun e none
      exact ⟨e ▸ hb, hl, e0 ▸ hk⟩
  have e2 : (E ∩ (fun ω (j : J) => Wn T t n ω j) ⁻¹' C ∩ fl T t n ⁻¹' {k} : Set Ω)
      =ᵐ[P] (past T a ⁻¹' D ∩ (fun ω w => inc T a w ω) ⁻¹' C' : Set Ω) := by
    filter_upwards [e1] with ω he
    change (ω ∈ E ∧ fl T t n ω = k) = (ω ∈ past T a ⁻¹' D) at he
    have hw : fl T t n ω = k → (fun j : J => Wn T t n ω j) = fun j : J => (inc T a j ω).toNNReal := fun hk => by
      funext j
      simp only [Wn, hk, inc, ← ha]
      exact NNReal.sub_def
    refine propext ?_
    show ((ω ∈ E ∧ (fun j : J => Wn T t n ω j) ∈ C) ∧ fl T t n ω = k) ↔
      (ω ∈ past T a ⁻¹' D ∧ (fun j : J => (inc T a j ω).toNNReal) ∈ C)
    constructor
    · rintro ⟨⟨hE', hW⟩, hk⟩
      exact ⟨he ▸ ⟨hE', hk⟩, hw hk ▸ hW⟩
    · rintro ⟨hD', hW⟩
      have := he.symm ▸ hD'
      exact ⟨⟨this.1, (hw this.2).symm ▸ hW⟩, this.2⟩
  have ind : IndepFun (past T a) (fun ω w => inc T a w ω) P := by
    have e : past T a = (fun x (r : Iic a) => (x r).toNNReal) ∘ fun ω (r : Iic a) => (T r ω : ℝ) := by
      funext ω r
      simp [past]
    rw [e]
    exact (MoT.Pf.S02_B3bL.indep_past (X := fun v ω => (T v ω : ℝ)) (fun v => (meas_real h v).aemeasurable)
      h.stable.indep h.stable.zero a).comp (ψ := id)
      (Measurable.of_eval fun r : Iic a => (measurable_pi_apply r).real_toNNReal) measurable_id
  rw [measure_congr e2, measure_congr e1, ind.measure_inter_preimage_eq_mul _ _ mD mC']
  congr 1
  have e3 : (fun ω w => (T w ω : ℝ)) ⁻¹' C' = (fun ω (j : J) => T j ω) ⁻¹' C := by
    ext ω
    simp only [hC', mem_preimage, Real.toNNReal_coe]
  rw [← e3]
  exact (law_shift h a).measure_mem_eq mC'

theorem restart_fin (h : Sub β P T) (t : ℝ≥0) (J : Finset ℝ≥0) {B : Set (Option ℝ≥0 → ℝ≥0)}
    (hB : MeasurableSet B) {C : Set (J → ℝ≥0)} (hC : MeasurableSet C) :
    P (VV T t ⁻¹' B ∩ (fun ω (j : J) => WW T t ω j) ⁻¹' C)
      = P (VV T t ⁻¹' B) * P ((fun ω (j : J) => T j ω) ⁻¹' C) := by
  set E := VV T t ⁻¹' B with hE
  have mT : Measurable fun ω (j : J) => T j ω := Measurable.of_eval fun j => h.meas _
  have mW : Measurable fun ω (j : J) => WW T t ω j :=
    Measurable.of_eval fun j => (measurable_pi_apply (j : ℝ≥0)).comp (meas_WW h t)
  have mWn : ∀ n, Measurable fun ω (j : J) => Wn T t n ω j := fun n => Measurable.of_eval fun j =>
    (meas_at h (meas_fl h t n) fun k => ((k : ℝ≥0) + 1) * hh n + j).sub
      (meas_at h (meas_fl h t n) fun k => ((k : ℝ≥0) + 1) * hh n)
  have hlev : ∀ n, (P.restrict E).map (fun ω (j : J) => Wn T t n ω j)
      = P E • P.map (fun ω (j : J) => T j ω) := fun n => by
    ext S hS
    rw [Measure.map_apply (mWn n) hS, Measure.restrict_apply (mWn n hS), Measure.smul_apply,
      Measure.map_apply mT hS, smul_eq_mul, inter_comm]
    exact level h t n J hB hS
  have : IsFiniteMeasure (P E • P.map (fun ω (j : J) => T j ω)) :=
    Measure.smul_finite _ (measure_ne_top P E)
  have main : (P.restrict E).map (fun ω (j : J) => WW T t ω j) = P E • P.map (fun ω (j : J) => T j ω) := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    rw [integral_map mW.aemeasurable g.continuous.aestronglyMeasurable]
    have h1 : Tendsto (fun n => ∫ ω, g (fun j : J => Wn T t n ω j) ∂P.restrict E) atTop
        (𝓝 (∫ ω, g (fun j : J => WW T t ω j) ∂P.restrict E)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
        (fun n => (g.continuous.measurable.comp (mWn n)).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => g.norm_coe_le_norm _) (ae_restrict_of_ae ?_)
      filter_upwards [ae_path h] with ω hω
      refine (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
      have e : WW T t ω j = T (Lm T t ω + j) ω - T (Lm T t ω) ω := by
        simp only [WW, Tat_eq hω]
      rw [e]
      refine Tendsto.sub ?_ (hω.tendsto_up (Lm T t ω))
      exact hω.tendsto (u := fun n => up n (Lm T t ω) + j) (fun n => add_le_add (lt_up n _).le le_rfl)
        ((tendsto_of_between (fun n => (lt_up n _).le) (fun n => up_le n _)).add_const _)
    have h2 : ∀ n, ∫ ω, g (fun j : J => Wn T t n ω j) ∂P.restrict E
        = ∫ y, g y ∂(P E • P.map (fun ω (j : J) => T j ω)) := fun n => by
      rw [← hlev n, integral_map (mWn n).aemeasurable g.continuous.aestronglyMeasurable]
    simp only [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have := congrArg (fun μ : Measure (J → ℝ≥0) => μ C) main
  simp only [Measure.map_apply mW hC, Measure.restrict_apply (mW hC), Measure.smul_apply,
    Measure.map_apply mT hC, smul_eq_mul] at this
  rwa [inter_comm] at this

theorem restart_thm (h : Sub β P T) (t : ℝ≥0) :
    IndepFun (VV T t) (WW T t) P ∧ IdentDistrib (WW T t) (fun ω u => T u ω) P P := by
  have mW := meas_WW h t
  have mT : Measurable fun ω u => T u ω := Measurable.of_eval fun u => h.meas _
  have key : ∀ B : Set (Option ℝ≥0 → ℝ≥0), MeasurableSet B →
      (P.restrict (VV T t ⁻¹' B)).map (WW T t) = P (VV T t ⁻¹' B) • P.map (fun ω u => T u ω) := by
    intro B hB
    refine ext_of_generate_finite (measurableCylinders fun _ : ℝ≥0 => ℝ≥0)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) ?_
    · obtain ⟨J, C, hC, rfl⟩ := (mem_measurableCylinders _).1 hs
      have mc : MeasurableSet (cylinder J C : Set (ℝ≥0 → ℝ≥0)) := hC.cylinder J
      rw [Measure.map_apply mW mc, Measure.restrict_apply (mW mc), Measure.smul_apply, Measure.map_apply mT mc,
        smul_eq_mul, inter_comm]
      exact restart_fin h t J hB hC
    · have := (Measure.isProbabilityMeasure_map_iff (μ := P) mT.aemeasurable).2 inferInstance
      rw [Measure.map_apply mW MeasurableSet.univ, Measure.smul_apply, Measure.map_apply mT MeasurableSet.univ]
      simp
  have law : P.map (WW T t) = P.map (fun ω u => T u ω) := by
    simpa using key univ MeasurableSet.univ
  refine ⟨?_, ⟨mW.aemeasurable, mT.aemeasurable, law⟩⟩
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun B C hB hC => ?_
  have h1 := congrArg (fun μ : Measure (ℝ≥0 → ℝ≥0) => μ C) (key B hB)
  have h2 := congrArg (fun μ : Measure (ℝ≥0 → ℝ≥0) => μ C) law
  simp only [Measure.map_apply mW hC, Measure.restrict_apply (mW hC), Measure.smul_apply,
    Measure.map_apply mT hC, smul_eq_mul] at h1 h2
  rw [inter_comm, h1, h2]

theorem restart_path (h : Sub β P T) (t : ℝ≥0) :
    IndepFun (fun ω => (invR (fun v => T v ω) t, fun u => T (min u (invR (fun v => T v ω) t)) ω))
        (fun ω u => T (invR (fun v => T v ω) t + u) ω - T (invR (fun v => T v ω) t) ω) P ∧
      IdentDistrib (fun ω u => T (invR (fun v => T v ω) t + u) ω - T (invR (fun v => T v ω) t) ω)
        (fun ω u => T u ω) P P := by
  obtain ⟨h1, h2⟩ := restart_thm h t
  have eW : WW T t =ᵐ[P] fun ω u => T (invR (fun v => T v ω) t + u) ω - T (invR (fun v => T v ω) t) ω := by
    filter_upwards [ae_path h] with ω hω
    funext u
    simp only [WW, Tat_eq hω, Lm_eq hω]
  have eV : (fun ω => (VV T t ω none, fun u => VV T t ω (some u))) =ᵐ[P]
      fun ω => (invR (fun v => T v ω) t, fun u => T (min u (invR (fun v => T v ω) t)) ω) := by
    filter_upwards [ae_path h] with ω hω
    refine Prod.ext (Lm_eq hω t) (funext fun u => ?_)
    show Tat T (fun ω => min u (Lm T t ω)) ω = _
    rw [Tat_eq hω, Lm_eq hω]
  have mφ : Measurable fun x : Option ℝ≥0 → ℝ≥0 => (x none, fun u : ℝ≥0 => x (some u)) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun u => measurable_pi_apply _)
  exact ⟨(h1.comp mφ measurable_id).congr eV eW,
    (IdentDistrib.of_ae_eq h2.aemeasurable_fst eW).symm.trans h2⟩

/-! ## The Laplace transform of the next point after an exponential time -/

open MoT.Pf.S02_B4a in
theorem real_Ico {lam : ℝ} (hlam : 0 < lam) {c d : ℝ≥0} (hcd : c ≤ d) :
    eps lam (Ico c d) = ENNReal.ofReal (Real.exp (-(lam * c)) - Real.exp (-(lam * d))) := by
  have := isProb hlam
  have h1 : ∀ c : ℝ≥0, (eps lam).real (Ici c) = Real.exp (-(lam * c)) := fun c => by
    rw [← tail_Ici hlam c, ← integral_indicator_one measurableSet_Ici]
    rfl
  have h2 : (eps lam).real (Ico c d) = Real.exp (-(lam * c)) - Real.exp (-(lam * d)) := by
    rw [← Ici_diff_Ici, measureReal_diff (Ici_subset_Ici.2 hcd) measurableSet_Ici, h1, h1]
  rw [← h2, ofReal_measureReal]

/-- The ratio of the geometric sum. -/
theorem tendsto_ratio {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun n => (Real.exp (-(hh n * a)) - Real.exp (-(hh n * b))) / (1 - Real.exp (-(hh n * b))))
      atTop (𝓝 ((b - a) / b)) := by
  have h0 : Tendsto (fun n => (hh n : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using NNReal.tendsto_coe.2 tendsto_hh,
      Eventually.of_forall fun n => (NNReal.coe_pos.2 (hh_pos n)).ne'⟩
  have sl : ∀ c : ℝ, Tendsto (fun n => (hh n : ℝ)⁻¹ * (Real.exp (-(hh n * c)) - 1)) atTop (𝓝 (-c)) := fun c => by
    have hd : HasDerivAt (fun x : ℝ => Real.exp (-(x * c))) (-c) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const c).neg).exp
      simpa using this
    have := hd.tendsto_slope_zero.comp h0
    simpa [Function.comp_def] using this
  have lim := ((sl a).sub (sl b)).div ((sl b).neg) (by simpa using hb.ne')
  have e : (-a - -b) / - -b = (b - a) / b := by
    rw [neg_neg]; congr 1; ring
  rw [e] at lim
  refine lim.congr fun n => ?_
  have hn : (hh n : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hh_pos n)).ne'
  have : (hh n : ℝ)⁻¹ ≠ 0 := inv_ne_zero hn
  simp only [Pi.div_apply]
  rw [← mul_sub, ← mul_neg ((hh n : ℝ)⁻¹), mul_div_mul_left _ _ this]
  congr 1 <;> ring

/-- The approximation of `exp (-s * next F t)` by the cells of the grid of step `hh n`. -/
def HE (T : ℝ≥0 → Ω → ℝ≥0) (s : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∑' k : ℕ, (Ico (T ((k : ℝ≥0) * hh n) ω) (T (((k : ℝ≥0) + 1) * hh n) ω)).indicator
    (fun _ => ENNReal.ofReal (Real.exp (-(s * T (((k : ℝ≥0) + 1) * hh n) ω)))) t

theorem meas_HE_term (h : Sub β P T) (s : ℝ) (n k : ℕ) :
    Measurable fun p : ℝ≥0 × Ω => (Ico (T ((k : ℝ≥0) * hh n) p.2) (T (((k : ℝ≥0) + 1) * hh n) p.2)).indicator
      (fun _ => ENNReal.ofReal (Real.exp (-(s * T (((k : ℝ≥0) + 1) * hh n) p.2)))) p.1 := by
  have m1 : Measurable fun p : ℝ≥0 × Ω => T ((k : ℝ≥0) * hh n) p.2 := (h.meas _).comp measurable_snd
  have m2 : Measurable fun p : ℝ≥0 × Ω => T (((k : ℝ≥0) + 1) * hh n) p.2 := (h.meas _).comp measurable_snd
  have mS : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ Ico (T ((k : ℝ≥0) * hh n) p.2) (T (((k : ℝ≥0) + 1) * hh n) p.2)} :=
    (measurableSet_le m1 measurable_fst : MeasurableSet {p : ℝ≥0 × Ω | T ((k : ℝ≥0) * hh n) p.2 ≤ p.1}).inter
      (measurableSet_lt measurable_fst m2 : MeasurableSet {p : ℝ≥0 × Ω | p.1 < T (((k : ℝ≥0) + 1) * hh n) p.2})
  have mf : Measurable fun p : ℝ≥0 × Ω => ENNReal.ofReal (Real.exp (-(s * T (((k : ℝ≥0) + 1) * hh n) p.2))) :=
    (Real.measurable_exp.comp ((measurable_coe_nnreal_real.comp m2).const_mul s).neg).ennreal_ofReal
  exact mf.indicator mS

theorem meas_HE (h : Sub β P T) (s : ℝ) (n : ℕ) : Measurable fun p : ℝ≥0 × Ω => HE T s n p.1 p.2 :=
  Measurable.ennreal_tsum fun k => meas_HE_term h s n k

/-- On a good path exactly one cell holds `t`. -/
theorem HE_eq {ω : Ω} (hx : Path fun v => T v ω) (s : ℝ) (n : ℕ) (t : ℝ≥0) :
    ∃ k : ℕ, HE T s n t ω = ENNReal.ofReal (Real.exp (-(s * T (((k : ℝ≥0) + 1) * hh n) ω))) ∧
      invR (fun v => T v ω) t ≤ ((k : ℝ≥0) + 1) * hh n ∧
      ((k : ℝ≥0) + 1) * hh n ≤ invR (fun v => T v ω) t + hh n := by
  classical
  have hex : ∃ k : ℕ, t < T (((k : ℝ≥0) + 1) * hh n) ω := by
    obtain ⟨v, hv⟩ := (hx.unbdd.eventually_gt_atTop t).exists
    obtain ⟨m, hm⟩ := exists_nat_ge (v / hh n)
    rw [div_le_iff₀ (hh_pos n)] at hm
    exact ⟨m, hv.trans_le (hx.mono.monotone (hm.trans (mul_le_mul_left le_self_add _)))⟩
  set k := Nat.find hex with hk
  have hk1 : t < T (((k : ℝ≥0) + 1) * hh n) ω := Nat.find_spec hex
  have hk0 : T ((k : ℝ≥0) * hh n) ω ≤ t := by
    rcases Nat.eq_zero_or_eq_succ_pred k with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul, hx.zero]; exact zero_le
    · have := Nat.find_min hex (show k.pred < Nat.find hex by omega)
      rw [h0]; push_cast; exact not_lt.1 this
  have hup : invR (fun v => T v ω) t ≤ ((k : ℝ≥0) + 1) * hh n :=
    csInf_le (OrderBot.bddBelow {u | t < T u ω}) hk1
  refine ⟨k, ?_, hup, ?_⟩
  · rw [HE, tsum_eq_single k]
    · exact indicator_of_mem (mem_Ico.2 ⟨hk0, hk1⟩) _
    · intro j hj
      refine indicator_of_notMem (fun hjm => hj ?_) _
      have a1 : (j : ℝ≥0) * hh n < ((k : ℝ≥0) + 1) * hh n := hx.mono.lt_iff_lt.1 (lt_of_le_of_lt hjm.1 hk1)
      have a2 : (k : ℝ≥0) * hh n < ((j : ℝ≥0) + 1) * hh n := hx.mono.lt_iff_lt.1 (lt_of_le_of_lt hk0 hjm.2)
      have b1 := lt_of_mul_lt_mul_right a1 zero_le
      have b2 := lt_of_mul_lt_mul_right a2 zero_le
      have c1 : j < k + 1 := by exact_mod_cast b1
      have c2 : k < j + 1 := by exact_mod_cast b2
      omega
  · have : (k : ℝ≥0) * hh n ≤ invR (fun v => T v ω) t := by
      refine le_csInf ?_ fun v hv => ?_
      · exact (hx.unbdd.eventually_gt_atTop t).exists
      · exact (hx.mono.lt_iff_lt.1 (lt_of_le_of_lt hk0 hv)).le
    rw [add_mul, one_mul]
    exact add_le_add this le_rfl

open MoT.Pf.S02_B4a in
theorem term_int (h : Sub β P T) {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) (n k : ℕ) :
    ∫⁻ ω, ∫⁻ t, (Ico (T ((k : ℝ≥0) * hh n) ω) (T (((k : ℝ≥0) + 1) * hh n) ω)).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-(s * T (((k : ℝ≥0) + 1) * hh n) ω)))) t ∂eps lam ∂P
      = ENNReal.ofReal (Real.exp (-(hh n * (s + lam) ^ β)) ^ k *
          (Real.exp (-(hh n * s ^ β)) - Real.exp (-(hh n * (s + lam) ^ β)))) := by
  set a : ℝ≥0 := (k : ℝ≥0) * hh n with ha
  set b : ℝ≥0 := ((k : ℝ≥0) + 1) * hh n with hb
  have hab : a ≤ b := mul_le_mul_left (le_self_add) _
  have hba : b - a = hh n := by
    rw [hb, add_mul, one_mul, ← ha, add_tsub_cancel_left]
  have hsl : 0 < s + lam := add_pos hs hlam
  set F : Ω → ℝ := fun ω => Real.exp (-((s + lam) * T a ω)) * Real.exp (-(s * ((T b ω : ℝ) - T a ω))) with hF
  set G : Ω → ℝ := fun ω => Real.exp (-((s + lam) * T b ω)) with hG
  have e1 : ∀ᵐ ω ∂P, (∫⁻ t, (Ico (T a ω) (T b ω)).indicator
      (fun _ => ENNReal.ofReal (Real.exp (-(s * T b ω)))) t ∂eps lam) = ENNReal.ofReal (F ω - G ω) ∧
      0 ≤ F ω - G ω := by
    filter_upwards [ae_path h] with ω hω
    have hT : T a ω ≤ T b ω := hω.mono.monotone hab
    have eq : Real.exp (-(s * T b ω)) * (Real.exp (-(lam * T a ω)) - Real.exp (-(lam * T b ω))) = F ω - G ω := by
      simp only [hF, hG]
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    have nn : 0 ≤ Real.exp (-(lam * T a ω)) - Real.exp (-(lam * T b ω)) := by
      rw [sub_nonneg, Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hT) hlam.le
    refine ⟨?_, eq ▸ mul_nonneg (Real.exp_pos _).le nn⟩
    rw [lintegral_indicator_const measurableSet_Ico, real_Ico hlam hT, ← ENNReal.ofReal_mul (Real.exp_pos _).le, eq]
  have mTa := meas_real h a
  have mTb := meas_real h b
  have le1 : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 := fun x hx => Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
  have m1 : Measurable fun ω => Real.exp (-((s + lam) * T a ω)) := Real.measurable_exp.comp (mTa.const_mul _).neg
  have m2 : Measurable fun ω => Real.exp (-(s * ((T b ω : ℝ) - T a ω))) :=
    Real.measurable_exp.comp ((mTb.sub mTa).const_mul _).neg
  have mF : Measurable F := m1.mul m2
  have mG : Measurable G := Real.measurable_exp.comp (mTb.const_mul _).neg
  have iG : Integrable G P := by
    refine Integrable.of_bound mG.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le1 _ (mul_nonneg hsl.le (NNReal.coe_nonneg _))
  have iF : Integrable F P := by
    refine Integrable.of_bound mF.aestronglyMeasurable 1 ?_
    filter_upwards [ae_path h] with ω hω
    have hT : (T a ω : ℝ) ≤ T b ω := NNReal.coe_le_coe.2 (hω.mono.monotone hab)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact mul_le_one₀ (le1 _ (mul_nonneg hsl.le (NNReal.coe_nonneg _))) (Real.exp_pos _).le
      (le1 _ (mul_nonneg hs.le (sub_nonneg.2 hT)))
  have ind : IndepFun (fun ω => Real.exp (-((s + lam) * T a ω)))
      (fun ω => Real.exp (-(s * ((T b ω : ℝ) - T a ω)))) P := by
    have h0 := MoT.Pf.S02_B3bL.indep_past (X := fun v ω => (T v ω : ℝ)) (fun v => (meas_real h v).aemeasurable)
      h.stable.indep h.stable.zero a
    have m1 : Measurable fun x : Iic a → ℝ => Real.exp (-((s + lam) * x ⟨a, self_mem_Iic⟩)) := by fun_prop
    have m2 : Measurable fun z : ℝ≥0 → ℝ => Real.exp (-(s * z (hh n))) := by fun_prop
    have e : a + hh n = b := by rw [hb, add_mul, one_mul]
    have := h0.comp m1 m2
    simpa only [Function.comp_def, e] using this
  have iF' : ∫ ω, F ω ∂P = Real.exp (-(a * (s + lam) ^ β)) * Real.exp (-(hh n * s ^ β)) := by
    rw [hF, ind.integral_fun_mul_eq_mul_integral m1.aestronglyMeasurable m2.aestronglyMeasurable, lap h a hsl.le,
      stat_lap h hab hs.le, hba]
  have e2 : ∫ ω, F ω - G ω ∂P
      = Real.exp (-(hh n * (s + lam) ^ β)) ^ k *
          (Real.exp (-(hh n * s ^ β)) - Real.exp (-(hh n * (s + lam) ^ β))) := by
    have p1 : Real.exp (-(a * (s + lam) ^ β)) = Real.exp (-(hh n * (s + lam) ^ β)) ^ k := by
      rw [← Real.exp_nat_mul, ha]; congr 1; push_cast; ring
    have p2 : Real.exp (-(b * (s + lam) ^ β))
        = Real.exp (-(hh n * (s + lam) ^ β)) ^ k * Real.exp (-(hh n * (s + lam) ^ β)) := by
      rw [← pow_succ, ← Real.exp_nat_mul, hb]; congr 1; push_cast; ring
    rw [integral_sub iF iG, iF', hG, lap h b hsl.le, p1, p2, mul_sub]
  rw [lintegral_congr_ae (e1.mono fun ω hω => hω.1), ← e2]
  exact (ofReal_integral_eq_lintegral_ofReal (iF.sub iG) (e1.mono fun ω hω => hω.2)).symm

open MoT.Pf.S02_B4a in
theorem HE_int (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) (n : ℕ) :
    ∫⁻ t, ∫⁻ ω, HE T s n t ω ∂P ∂eps lam
      = ENNReal.ofReal ((Real.exp (-(hh n * s ^ β)) - Real.exp (-(hh n * (s + lam) ^ β))) /
          (1 - Real.exp (-(hh n * (s + lam) ^ β)))) := by
  have := isProb hlam
  set x := Real.exp (-(hh n * s ^ β)) with hx
  set r := Real.exp (-(hh n * (s + lam) ^ β)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff, neg_lt_zero]
    exact mul_pos (NNReal.coe_pos.2 (hh_pos n)) (Real.rpow_pos_of_pos (add_pos hs hlam) _)
  have hxr : r ≤ x := by
    rw [hr, hx, Real.exp_le_exp, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    exact Real.rpow_le_rpow hs.le (le_add_of_nonneg_right hlam.le) hβ.1.le
  rw [lintegral_lintegral_swap (meas_HE h s n).aemeasurable]
  have e1 : ∀ ω, ∫⁻ t, HE T s n t ω ∂eps lam
      = ∑' k : ℕ, ∫⁻ t, (Ico (T ((k : ℝ≥0) * hh n) ω) (T (((k : ℝ≥0) + 1) * hh n) ω)).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-(s * T (((k : ℝ≥0) + 1) * hh n) ω)))) t ∂eps lam := fun ω =>
    lintegral_tsum fun k => (measurable_const.indicator measurableSet_Ico).aemeasurable
  simp only [e1]
  rw [lintegral_tsum fun k => (Measurable.lintegral_prod_left' (meas_HE_term h s n k)).aemeasurable]
  simp only [term_int h hs hlam n, ← hx, ← hr]
  have sm : Summable fun k : ℕ => r ^ k * (x - r) := (summable_geometric_of_lt_one hr0 hr1).mul_right _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (pow_nonneg hr0 k) (sub_nonneg.2 hxr)) sm,
    tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1, inv_mul_eq_div]

open MoT.Pf.S02_B4a in
theorem next_exp_thm (h : Sub β P T) (hβ : β ∈ Ioo (0 : ℝ) 1) {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    ∫ t, (∫ ω, Real.exp (-s * next (closure (range fun v => T v ω)) t.toNNReal) ∂P) ∂expMeasure lam
      = 1 - (s / (s + lam)) ^ β := by
  have := isProb hlam
  set F : ℝ≥0 → Ω → ℝ := fun t ω => Real.exp (-s * next (closure (range fun v => T v ω)) t) with hF
  have key : ∫ t, (∫ ω, F t ω ∂P) ∂eps lam = 1 - (s / (s + lam)) ^ β := by
    have le1 : ∀ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * x))) ≤ 1 := fun x => by
      rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hs.le x.2
    have HEle : ∀ n t, ∀ᵐ ω ∂P, HE T s n t ω ≤ 1 := fun n t => by
      filter_upwards [ae_path h] with ω hω
      obtain ⟨k, hk, -⟩ := HE_eq hω s n t
      rw [hk]; exact le1 _
    have mF : ∀ t, AEMeasurable (F t) P := fun t =>
      Real.measurable_exp.comp_aemeasurable
        ((measurable_coe_nnreal_real.comp_aemeasurable (next_thm h hβ t).1).const_mul (-s))
    set G : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P with hG
    have lim1 : ∀ t, Tendsto (fun n => ∫⁻ ω, HE T s n t ω ∂P) atTop (𝓝 (G t)) := fun t => by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
        (fun n => (meas_HE h s n).comp measurable_prodMk_left) (fun n => HEle n t) (by simp) ?_
      filter_upwards [ae_path h, (next_thm h hβ t).2] with ω hω hn
      choose k hk h1 h2 using fun n => HE_eq hω s n t
      have hT : Tendsto (fun n => T (((k n : ℝ≥0) + 1) * hh n) ω) atTop (𝓝 (T (invR (fun v => T v ω) t) ω)) :=
        hω.tendsto h1 (tendsto_of_between h1 h2)
      have hc : Continuous fun y : ℝ≥0 => ENNReal.ofReal (Real.exp (-(s * y))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have := (hc.tendsto _).comp hT
      simp only [Function.comp_def] at this
      have e : ENNReal.ofReal (F t ω)
          = ENNReal.ofReal (Real.exp (-(s * T (invR (fun v => T v ω) t) ω))) := by
        simp only [hF, hn.1, neg_mul]
      rw [e]
      exact this.congr fun n => (hk n).symm
    have mH : ∀ n, Measurable fun t => ∫⁻ ω, HE T s n t ω ∂P := fun n =>
      Measurable.lintegral_prod_right' (meas_HE h s n)
    have mG : Measurable G := measurable_of_tendsto_metrizable mH (tendsto_pi_nhds.2 lim1)
    have lim2 : Tendsto (fun n => ∫⁻ t, ∫⁻ ω, HE T s n t ω ∂P ∂eps lam) atTop (𝓝 (∫⁻ t, G t ∂eps lam)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) mH (fun n => ae_of_all _ fun t => ?_)
        (by simp) (ae_of_all _ lim1)
      calc ∫⁻ ω, HE T s n t ω ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono_ae (HEle n t)
        _ = 1 := by simp
    have hsl : 0 < s + lam := add_pos hs hlam
    set A := s ^ β with hA
    set B := (s + lam) ^ β with hB
    have hBp : 0 < B := Real.rpow_pos_of_pos hsl _
    have val : (B - A) / B = 1 - (s / (s + lam)) ^ β := by
      rw [Real.div_rpow hs.le hsl.le, ← hA, ← hB, sub_div, div_self hBp.ne']
    have nn : 0 ≤ (B - A) / B :=
      div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hs.le (le_add_of_nonneg_right hlam.le) hβ.1.le)) hBp.le
    have lim3 : Tendsto (fun n => ∫⁻ t, ∫⁻ ω, HE T s n t ω ∂P ∂eps lam) atTop
        (𝓝 (ENNReal.ofReal ((B - A) / B))) := by
      simp only [HE_int h hβ hs hlam, ← hA, ← hB]
      exact ENNReal.tendsto_ofReal (tendsto_ratio hBp)
    have eG : ∫⁻ t, G t ∂eps lam = ENNReal.ofReal ((B - A) / B) := tendsto_nhds_unique lim2 lim3
    have Gle : ∀ t, G t ≤ 1 := fun t => by
      calc G t ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by
            simp only [hF, neg_mul]; exact le1 _
        _ = 1 := by simp
    have e3 : ∀ t, ∫ ω, F t ω ∂P = (G t).toReal := fun t =>
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le) (mF t).aestronglyMeasurable
    simp only [e3]
    rw [integral_toReal mG.aemeasurable (ae_of_all _ fun t => (Gle t).trans_lt ENNReal.one_lt_top), eG,
      ENNReal.toReal_ofReal nn, val]
  rw [← key, eps, integral_map measurable_real_toNNReal.aemeasurable]
  have mF : AEStronglyMeasurable (fun t => ∫ ω, F t ω ∂P) ((expMeasure lam).map Real.toNNReal) := by
    have : Antitone fun t => ∫ ω, F t ω ∂P := by
      intro t u htu
      have int : ∀ v, Integrable (F v) P := fun v => by
        refine Integrable.of_bound (Real.measurable_exp.comp_aemeasurable
          ((measurable_coe_nnreal_real.comp_aemeasurable (next_thm h hβ v).1).const_mul (-s))).aestronglyMeasurable
          1 (ae_of_all _ fun ω => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg hs.le (NNReal.coe_nonneg _)
      refine integral_mono_ae (int u) (int t) ?_
      filter_upwards [ae_path h, (next_thm h hβ t).2, (next_thm h hβ u).2] with ω hω h1 h2
      simp only [hF, h1.1, h2.1, neg_mul, Real.exp_le_exp, neg_le_neg_iff]
      refine mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (hω.mono.monotone ?_)) hs.le
      exact csInf_le_csInf (OrderBot.bddBelow _) (hω.unbdd.eventually_gt_atTop u).exists
        fun v hv => lt_of_le_of_lt htu hv
    exact this.measurable.aestronglyMeasurable
  exact mF

end MoT.Pf.S02_B3b

namespace MoT.Pf.S02_B3b

/-! ## The statements for the Poisson sum -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Measure (ℝ≥0 × ℝ≥0)} {β : ℝ}

/-- A measurable version of the subordinator of a Poisson sum. -/
theorem bridge (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∃ T : ℝ≥0 → Ω → ℝ≥0, Sub β P T ∧ ∀ᵐ ω ∂P, subT (N ω) = fun v => T v ω := by
  have hNm : AEMeasurable N P := MoT.POIA.aemeasurable hN
  set N' := hNm.mk N with hN'
  set T : ℝ≥0 → Ω → ℝ≥0 := fun v ω => subT (N' ω) v with hTd
  have he : ∀ᵐ ω ∂P, subT (N ω) = fun v => T v ω := by
    filter_upwards [hNm.ae_eq_mk] with ω h
    funext v
    simp only [hTd, hN', h]
  have mT : ∀ v, Measurable (T v) := fun v => by
    have e : T v = fun ω => (∫⁻ p, (Iic v ×ˢ univ).indicator (fun p : ℝ≥0 × ℝ≥0 => (p.2 : ℝ≥0∞)) p
        ∂N' ω).toNNReal := by
      funext ω
      rw [lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
      rfl
    rw [e]
    have mf : Measurable ((Iic v ×ˢ univ).indicator fun p : ℝ≥0 × ℝ≥0 => (p.2 : ℝ≥0∞)) :=
      (measurable_coe_nnreal_ennreal.comp measurable_snd).indicator (measurableSet_Iic.prod MeasurableSet.univ)
    exact ((Measure.measurable_lintegral mf).comp hNm.measurable_mk).ennreal_toNNReal
  have hst := sub_stable hβ hN
  have ee : ∀ v, (fun ω => (subT (N ω) v : ℝ)) =ᵐ[P] fun ω => (T v ω : ℝ) := fun v =>
    he.mono fun ω h => by simp only [h]
  have ed : ∀ a b, (fun ω => (subT (N ω) b : ℝ) - subT (N ω) a) =ᵐ[P] fun ω => (T b ω : ℝ) - T a ω := fun a b =>
    he.mono fun ω h => by simp only [h]
  have ep : ∀ᵐ ω ∂P, path (fun v ω => (T v ω : ℝ)) ω = path (fun v ω => (subT (N ω) v : ℝ)) ω :=
    he.mono fun ω h => by
      funext v
      simp only [path, h]
  refine ⟨T, ⟨mT, ?_, ?_, ?_⟩, he⟩
  · refine
      { meas := fun v => (hst.meas v).congr (ee v)
        zero := ?_
        indep := fun n t ht => (hst.indep n t ht).congr fun i => ed _ _
        stat := fun a b hab => ?_
        cadlag := ?_
        mono := ?_
        laplace := fun v q hq => ?_ }
    · filter_upwards [hst.zero, ee 0] with ω h1 h2
      rw [← h2]
      exact h1
    · have h1 := hst.stat a b hab
      exact (IdentDistrib.of_ae_eq h1.aemeasurable_fst (ed a b)).symm.trans
        (h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd (ee (b - a))))
    · filter_upwards [hst.cadlag, ep] with ω h1 h2
      rw [h2]
      exact h1
    · filter_upwards [hst.mono, ep] with ω h1 h2
      rw [h2]
      exact h1
    · rw [← hst.laplace v q hq]
      exact integral_congr_ae ((ee v).symm.mono fun ω h => by simp only [h])
  · filter_upwards [sub_strictMono hβ hN, he] with ω h1 h2
    rwa [h2] at h1
  · filter_upwards [sub_range hβ hN, he] with ω h1 h2
    rw [subRange, h2] at h1
    exact h1.1

/-- The next point after `t`, and what lies after it. -/
theorem sub_next (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) (t : ℝ≥0) :
    AEMeasurable (fun ω => next (subRange (N ω)) t) P ∧
    ∀ᵐ ω ∂P, next (subRange (N ω)) t = subT (N ω) (invR (subT (N ω)) t) ∧
      shiftSet (subRange (N ω)) (subT (N ω) (invR (subT (N ω)) t)) =
        closure (Set.range fun u => subT (N ω) (invR (subT (N ω)) t + u) - subT (N ω) (invR (subT (N ω)) t)) := by
  obtain ⟨T, hT, he⟩ := bridge hβ hN
  obtain ⟨h1, h2⟩ := next_thm hT hβ t
  refine ⟨h1.congr (he.mono fun ω h => by simp only [subRange, h]), ?_⟩
  filter_upwards [h2, he] with ω h3 h4
  simp only [subRange, h4]
  exact h3

/-- The subordinator restarts at the passage time over `t`. -/
theorem sub_restart (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) (t : ℝ≥0) :
    IndepFun (fun ω => (invR (subT (N ω)) t, fun u => subT (N ω) (min u (invR (subT (N ω)) t))))
        (fun ω u => subT (N ω) (invR (subT (N ω)) t + u) - subT (N ω) (invR (subT (N ω)) t)) P ∧
      IdentDistrib (fun ω u => subT (N ω) (invR (subT (N ω)) t + u) - subT (N ω) (invR (subT (N ω)) t))
        (fun ω u => subT (N ω) u) P P := by
  obtain ⟨T, hT, he⟩ := bridge hβ hN
  obtain ⟨h1, h2⟩ := restart_path hT t
  have eV : (fun ω => (invR (fun v => T v ω) t, fun u => T (min u (invR (fun v => T v ω) t)) ω)) =ᵐ[P]
      fun ω => (invR (subT (N ω)) t, fun u => subT (N ω) (min u (invR (subT (N ω)) t))) :=
    he.mono fun ω h => by simp only [h]
  have eW : (fun ω u => T (invR (fun v => T v ω) t + u) ω - T (invR (fun v => T v ω) t) ω) =ᵐ[P]
      fun ω u => subT (N ω) (invR (subT (N ω)) t + u) - subT (N ω) (invR (subT (N ω)) t) :=
    he.mono fun ω h => by simp only [h]
  have eT : (fun ω u => T u ω) =ᵐ[P] fun ω u => subT (N ω) u := he.mono fun ω h => by simp only [h]
  refine ⟨h1.congr eV eW, ?_⟩
  exact (IdentDistrib.of_ae_eq h2.aemeasurable_fst eW).symm.trans
    (h2.trans (IdentDistrib.of_ae_eq h2.aemeasurable_snd eT))

/-- The next point after an independent exponential time. -/
theorem sub_next_exp (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) {s lam : ℝ} (hs : 0 < s)
    (hlam : 0 < lam) :
    ∫ t, (∫ ω, Real.exp (-s * next (subRange (N ω)) t.toNNReal) ∂P) ∂expMeasure lam = 1 - (s / (s + lam)) ^ β := by
  obtain ⟨T, hT, he⟩ := bridge hβ hN
  have e : ∀ u : ℝ≥0, ∫ ω, Real.exp (-s * next (subRange (N ω)) u) ∂P
      = ∫ ω, Real.exp (-s * next (closure (range fun v => T v ω)) u) ∂P := fun u =>
    integral_congr_ae (he.mono fun ω h => by simp only [subRange, h])
  simp only [e]
  exact next_exp_thm hT hβ hs hlam

end MoT.Pf.S02_B3b
