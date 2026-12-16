import IGBlueprint.Chordal
import InteractingSLE.Frozen.Spec.exists_isIntegratedSLEEvolution
import InteractingSLE.Spec.Sec2.CriticalLifetime
import InteractingSLE.Spec.Sec2.AssemblyCode
import InteractingSLE.Spec.Sec2.AssemblyUnique
import InteractingSLE.Spec.Ito.FiltrationBasic
import InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution_ae_exists_isGeneratingTrace
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Toward the existence of a stage law

From an integrated driving evolution (Leo's `exists_isIntegratedSLEEvolution`, Theorem 2.2) we build
a measurable random `Drive` whose paths are continuous for every sample and frozen after the lifetime,
and which still `Evolves`. A measurable generating trace of that drive (`TraceStep`) is read off the
driver by Leo's Borel reconstruction `LP.drivingTrace`, and identified with the trace of IG I,
Theorem 1.3; from it the stage law exists.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.StageLaw

open IGBlueprint

/-! ### Dyadic times below a point -/

/-- The index `⌈2^n x⌉ − 1`. -/
def dIdx (n : ℕ) (x : ℝ≥0) : ℕ := ⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1

/-- The dyadic time strictly below `x > 0` at level `n`. -/
def dB (n : ℕ) (x : ℝ≥0) : ℝ≥0 := (dIdx n x : ℝ≥0) / 2 ^ n

theorem measurable_dIdx (n : ℕ) : Measurable (dIdx n) :=
  (measurable_from_nat (f := fun k : ℕ => k - 1)).comp
    (Nat.measurable_ceil.comp (measurable_const_mul _))

theorem dB_lt {x : ℝ≥0} (hx : 0 < x) (n : ℕ) : dB n x < x := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
  have hpos : 0 < (2 : ℝ≥0) ^ n * x := mul_pos h2 hx
  have hc : 1 ≤ ⌈(2 : ℝ≥0) ^ n * x⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
  have hlt := Nat.ceil_lt_add_one hpos.le
  have hsub : ((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = ⌈(2 : ℝ≥0) ^ n * x⌉₊ := by
    exact_mod_cast Nat.sub_add_cancel hc
  have key : ((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) < 2 ^ n * x := by
    rw [← hsub] at hlt
    exact lt_of_add_lt_add_right hlt
  unfold dB dIdx
  rw [div_lt_iff₀ h2, mul_comm x]
  exact key

theorem le_dB_add (x : ℝ≥0) (n : ℕ) : x ≤ dB n x + 1 / 2 ^ n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := pow_pos two_pos n
  unfold dB dIdx
  rw [← add_div, le_div_iff₀ h2]
  have h1 : (2 : ℝ≥0) ^ n * x ≤ ⌈(2 : ℝ≥0) ^ n * x⌉₊ := Nat.le_ceil _
  have h3 : ((⌈(2 : ℝ≥0) ^ n * x⌉₊ : ℕ) : ℝ≥0) ≤ ((⌈(2 : ℝ≥0) ^ n * x⌉₊ - 1 : ℕ) : ℝ≥0) + 1 := by
    exact_mod_cast (le_tsub_add : ⌈(2 : ℝ≥0) ^ n * x⌉₊ ≤ _ - 1 + 1)
  calc x * 2 ^ n = 2 ^ n * x := mul_comm _ _
    _ ≤ _ := h1.trans h3

theorem tendsto_dB {x : ℝ≥0} (hx : 0 < x) : Tendsto (fun n => dB n x) atTop (𝓝[<] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => dB_lt hx n⟩
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n => (dB_lt hx n).trans ha⟩
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ≥0) / 2 ^ n) atTop (𝓝 0) := by
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [(tendsto_order.1 hlim).2 (x - a) (tsub_pos_of_lt ha)] with n hn
  by_contra hcon
  replace hcon := not_lt.1 hcon
  have : x < a + (x - a) :=
    calc x ≤ dB n x + 1 / 2 ^ n := le_dB_add x n
      _ < a + (x - a) := add_lt_add_of_le_of_lt hcon hn
  rw [add_tsub_cancel_of_le ha.le] at this
  exact lt_irrefl _ this

theorem dB_lt_of_ne {T : ℝ≥0∞} (hT : T ≠ 0) (n : ℕ) : ((dB n T.toNNReal : ℝ≥0) : ℝ≥0∞) < T := by
  rcases eq_or_ne T ⊤ with h | htop
  · rw [h]; exact ENNReal.coe_lt_top
  · exact (ENNReal.coe_lt_coe.2 (dB_lt (ENNReal.toNNReal_pos hT htop) n)).trans_eq
      (ENNReal.coe_toNNReal htop)

/-! ### Continuous regularization through dyadic codes -/

/-- The path decoded from the dyadic values of `f` if they are uniformly continuous on every
`[0, N]`, and `0` otherwise. -/
def reg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if ∀ N : ℕ, InteractingSLE.Sec2.Assembly.UC (InteractingSLE.Sec2.Assembly.enc f) N then
    InteractingSLE.Sec2.Assembly.dec (InteractingSLE.Sec2.Assembly.enc f) t else 0

theorem continuous_reg (f : ℝ≥0 → ℝ) : Continuous (reg f) := by
  by_cases h : ∀ N : ℕ, InteractingSLE.Sec2.Assembly.UC (InteractingSLE.Sec2.Assembly.enc f) N
  · have e : reg f = InteractingSLE.Sec2.Assembly.dec (InteractingSLE.Sec2.Assembly.enc f) :=
      funext fun t => if_pos h
    rw [e]
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt t
    exact ((h N).continuousOn t (le_of_lt hN)).continuousAt (Iic_mem_nhds hN)
  · have e : reg f = fun _ => 0 := funext fun t => if_neg h
    rw [e]; exact continuous_const

theorem reg_eq {f : ℝ≥0 → ℝ} (hf : Continuous f) : reg f = f := by
  funext t
  rw [reg, if_pos fun N => InteractingSLE.Sec2.Assembly.uc_enc hf.continuousOn]
  exact InteractingSLE.Sec2.Assembly.dec_enc hf.continuousWithinAt

theorem measurable_reg {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) : Measurable fun ω => reg fun u => X u ω := by
  have hc : Measurable fun ω => InteractingSLE.Sec2.Assembly.enc fun u => X u ω :=
    measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun k => hX _
  have hS : MeasurableSet {ω | ∀ N : ℕ,
      InteractingSLE.Sec2.Assembly.UC (InteractingSLE.Sec2.Assembly.enc fun u => X u ω) N} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun N => hc (InteractingSLE.Sec2.Assembly.measurableSet_UC _)
  refine measurable_pi_iff.2 fun t => Measurable.ite hS ?_ measurable_const
  exact InteractingSLE.Sec2.Assembly.measurable_dec.comp (hc.prodMk measurable_const)

/-! ### Frozen paths -/

/-- A path killed at `T`. -/
def kill (T : ℝ≥0∞) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := if (t : ℝ≥0∞) < T then f t else 0

/-- The left limit of `f` at `T`, read on the dyadic times below `T`. -/
def endVal (T : ℝ≥0∞) (f : ℝ≥0 → ℝ) : ℝ := limUnder atTop fun n => f (dB n T.toNNReal)

/-- `f` before `T`, frozen at its left limit from `T` on; `x₀` when `T = 0`. -/
def frzVal (x₀ : ℝ) (T : ℝ≥0∞) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  if T = 0 then x₀ else if (t : ℝ≥0∞) < T then f t else endVal T f

/-- The continuous regularization of the frozen path. -/
def frzPath (x₀ : ℝ) (T : ℝ≥0∞) (f : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := reg (frzVal x₀ T f)

theorem frzVal_kill (x₀ : ℝ) (T : ℝ≥0∞) (f : ℝ≥0 → ℝ) :
    frzVal x₀ T (kill T f) = frzVal x₀ T f := by
  funext t
  by_cases h0 : T = 0
  · simp [frzVal, h0]
  by_cases ht : (t : ℝ≥0∞) < T
  · simp [frzVal, h0, ht, kill]
  · simp only [frzVal, endVal, h0, ht, if_false]
    congr 1
    funext n
    simp [kill, dB_lt_of_ne h0 n]

theorem measurable_endVal : Measurable fun p : ℝ≥0∞ × (ℝ≥0 → ℝ) => endVal p.1 p.2 := by
  unfold endVal
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  have hG : Measurable fun q : (ℝ≥0 → ℝ) × ℕ => q.1 ((q.2 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun k => by
      show Measurable fun x : ℝ≥0 → ℝ => x ((k : ℝ≥0) / 2 ^ n)
      exact measurable_pi_apply _
  exact hG.comp (measurable_snd.prodMk ((measurable_dIdx n).comp
    (ENNReal.measurable_toNNReal.comp measurable_fst)))

theorem measurable_frzVal (x₀ : ℝ) (t : ℝ≥0) :
    Measurable fun p : ℝ≥0∞ × (ℝ≥0 → ℝ) => frzVal x₀ p.1 p.2 t := by
  unfold frzVal
  exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      ((measurable_pi_apply t).comp measurable_snd) measurable_endVal)

/-- **The frozen path**: continuous, equal to `f` before `T`, constant from `T` on. -/
theorem frzVal_spec {x₀ : ℝ} {T : ℝ≥0∞} {f : ℝ≥0 → ℝ}
    (hc : ContinuousOn f {t | (t : ℝ≥0∞) < T}) (h0 : 0 < T → f 0 = x₀)
    (hlim : ∀ x : ℝ≥0, 0 < x → (x : ℝ≥0∞) = T → ∃ L, Tendsto f (𝓝[<] x) (𝓝 L)) :
    Continuous (frzVal x₀ T f) ∧ frzVal x₀ T f 0 = x₀ ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < T → frzVal x₀ T f t = f t) ∧
      ∀ t : ℝ≥0, T ≤ t → frzVal x₀ T f t = frzVal x₀ T f T.toNNReal := by
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → frzVal x₀ T f t = f t := fun t ht => by
    have hT0 : T ≠ 0 := (lt_of_le_of_lt zero_le ht).ne'
    simp [frzVal, ht, hT0]
  have hge : ∀ t : ℝ≥0, T ≤ t → frzVal x₀ T f t = frzVal x₀ T f T.toNNReal := fun t ht => by
    have htop : T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    have h1 : ¬ (t : ℝ≥0∞) < T := not_lt.2 ht
    have h2 : ¬ ((T.toNNReal : ℝ≥0) : ℝ≥0∞) < T := by
      rw [ENNReal.coe_toNNReal htop]; exact lt_irrefl _
    simp only [frzVal, h1, h2, if_false]
  have hzero : frzVal x₀ T f 0 = x₀ := by
    rcases eq_or_ne T 0 with hT | hT
    · simp [frzVal, hT]
    · rw [hlt 0 (by simpa using pos_iff_ne_zero.2 hT)]
      exact h0 (pos_iff_ne_zero.2 hT)
  refine ⟨?_, hzero, hlt, hge⟩
  rcases eq_or_ne T 0 with hT0 | hT0
  · have e : frzVal x₀ T f = fun _ => x₀ := funext fun t => by simp [frzVal, hT0]
    rw [e]; exact continuous_const
  rcases eq_or_ne T ⊤ with hTt | hTt
  · have e : frzVal x₀ T f = f :=
      funext fun t => hlt t (by rw [hTt]; exact ENNReal.coe_lt_top)
    rw [e]
    refine continuousOn_univ.1 (hc.mono fun t _ => ?_)
    show (t : ℝ≥0∞) < T
    rw [hTt]; exact ENNReal.coe_lt_top
  obtain ⟨x, rfl⟩ : ∃ x : ℝ≥0, (x : ℝ≥0∞) = T := ⟨T.toNNReal, ENNReal.coe_toNNReal hTt⟩
  have hx : 0 < x := by
    rw [pos_iff_ne_zero]; rintro rfl; exact hT0 ENNReal.coe_zero
  obtain ⟨L, hL⟩ := hlim x hx rfl
  have hend : endVal (x : ℝ≥0∞) f = L := by
    unfold endVal
    rw [ENNReal.toNNReal_coe]
    exact (hL.comp (tendsto_dB hx)).limUnder_eq
  have hgl : ∀ t, t < x → frzVal x₀ (x : ℝ≥0∞) f t = f t := fun t ht =>
    hlt t (ENNReal.coe_lt_coe.2 ht)
  have hgr : ∀ t, x ≤ t → frzVal x₀ (x : ℝ≥0∞) f t = L := fun t ht => by
    rw [frzVal, if_neg hT0, if_neg (not_lt.2 (ENNReal.coe_le_coe.2 ht)), hend]
  have hopen : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < (x : ℝ≥0∞)} :=
    isOpen_lt ENNReal.continuous_coe continuous_const
  have hon : ContinuousOn (frzVal x₀ (x : ℝ≥0∞) f) (Iic x) := by
    intro t ht
    rcases (show t ≤ x from ht).lt_or_eq with htx | htx
    · have hfc : ContinuousAt f t :=
        (hc t (ENNReal.coe_lt_coe.2 htx)).continuousAt (hopen.mem_nhds (ENNReal.coe_lt_coe.2 htx))
      refine (hfc.congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds htx] with s hs using (hgl s hs).symm
    · rw [htx]
      refine continuousWithinAt_Iio_iff_Iic.1 ?_
      rw [ContinuousWithinAt, hgr x le_rfl]
      exact hL.congr' (eventually_nhdsWithin_of_forall fun s hs => (hgl s hs).symm)
  have e : frzVal x₀ (x : ℝ≥0∞) f = frzVal x₀ (x : ℝ≥0∞) f ∘ fun t => min t x :=
    funext fun t => by
      rcases le_total t x with h | h
      · simp [min_eq_left h]
      · simp only [Function.comp_apply, min_eq_right h, hgr t h, hgr x le_rfl]
  rw [e]
  exact hon.comp_continuous (continuous_id.min continuous_const) fun t => min_le_right t x

theorem frzPath_eq {x₀ : ℝ} {T : ℝ≥0∞} {f : ℝ≥0 → ℝ} (h : Continuous (frzVal x₀ T f)) :
    frzPath x₀ T f = frzVal x₀ T f :=
  reg_eq h

theorem continuous_frzPath (x₀ : ℝ) (T : ℝ≥0∞) (f : ℝ≥0 → ℝ) : Continuous (frzPath x₀ T f) :=
  continuous_reg _

theorem measurable_frzPath {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {ζ : Ω → ℝ≥0∞} {X : ℝ≥0 → Ω → ℝ} (hX : InteractingSLE.AdaptedBefore 𝓕 ζ X) (x₀ : ℝ) :
    Measurable fun ω => frzPath x₀ (ζ ω) fun t => X t ω := by
  refine measurable_reg (X := fun u ω => frzVal x₀ (ζ ω) (fun s => X s ω) u) fun s => ?_
  have h := (measurable_frzVal x₀ s).comp ((InteractingSLE.Sec2.Assembly.measurable_lifetime hX).prodMk
    (measurable_pi_iff.2 (InteractingSLE.Sec2.Assembly.measurable_killedAt hX)))
  have e : (fun ω => frzVal x₀ (ζ ω) (fun s => X s ω) s) =
      fun ω => frzVal x₀ (ζ ω) (kill (ζ ω) fun s => X s ω) s :=
    funext fun ω => by rw [frzVal_kill]
  rw [e]; exact h

/-! ### The drive built from paths -/

/-- The padded force paths, frozen at `T`. -/
def mkV (w : Word) (T : ℝ≥0∞) (fL : Fin w.left.length → ℝ≥0 → ℝ)
    (fR : Fin w.right.length → ℝ≥0 → ℝ) : Side → ℕ → ℝ≥0 → ℝ
  | .left, i => if h : i < w.left.length then frzPath (w.xL ⟨i, h⟩) T (fL ⟨i, h⟩) else 0
  | .right, i => if h : i < w.right.length then frzPath (w.xR ⟨i, h⟩) T (fR ⟨i, h⟩) else 0

/-- The drive of lifetime `T` built from driving and force paths. -/
def mkDrive (w : Word) (T : ℝ≥0∞) (fW : ℝ≥0 → ℝ) (fL : Fin w.left.length → ℝ≥0 → ℝ)
    (fR : Fin w.right.length → ℝ≥0 → ℝ) : Drive where
  W := frzPath 0 T fW
  V := mkV w T fL fR
  life := T

theorem continuous_mkV (w : Word) (T : ℝ≥0∞) (fL : Fin w.left.length → ℝ≥0 → ℝ)
    (fR : Fin w.right.length → ℝ≥0 → ℝ) (s : Side) (i : ℕ) : Continuous (mkV w T fL fR s i) := by
  cases s
  · by_cases h : i < w.left.length
    · simp only [mkV, dif_pos h]; exact continuous_frzPath _ _ _
    · simp only [mkV, dif_neg h]; exact continuous_const
  · by_cases h : i < w.right.length
    · simp only [mkV, dif_pos h]; exact continuous_frzPath _ _ _
    · simp only [mkV, dif_neg h]; exact continuous_const

/-- The pathwise conclusions on a good sample. -/
def Good (k : ℝ) (w : Word) (b : ℝ≥0 → ℝ) (T : ℝ≥0∞) (fW : ℝ≥0 → ℝ)
    (fL : Fin w.left.length → ℝ≥0 → ℝ) (fR : Fin w.right.length → ℝ≥0 → ℝ) : Prop :=
  (mkDrive w T fW fL fR).frozen w ∧
    InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (mkDrive w T fW fL fR).W
      (fun i => (mkDrive w T fW fL fR).left w i) (fun j => (mkDrive w T fW fL fR).right w j) b T ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → (mkDrive w T fW fL fR).W t = fW t ∧
      (∀ i, (mkDrive w T fW fL fR).left w i t = fL i t) ∧
      ∀ j, (mkDrive w T fW fL fR).right w j t = fR j t

theorem mkDrive_good {k : ℝ} {w : Word} {T : ℝ≥0∞} {fW : ℝ≥0 → ℝ}
    {fL : Fin w.left.length → ℝ≥0 → ℝ} {fR : Fin w.right.length → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ}
    (hp : InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR fW fL fR b T)
    (hlim : ∀ x : ℝ≥0, 0 < x → (x : ℝ≥0∞) = T → ∃ (w₀ : ℝ) (vL₀ : Fin w.left.length → ℝ)
      (vR₀ : Fin w.right.length → ℝ), Tendsto (fun t => (fW t, fun i => fL i t, fun j => fR j t))
        (𝓝[<] x) (𝓝 (w₀, vL₀, vR₀))) :
    Good k w b T fW fL fR := by
  have sW := frzVal_spec (x₀ := 0) hp.2.2.2.1 (fun _ => hp.1) fun x hx hT => by
    obtain ⟨a, _, _, h⟩ := hlim x hx hT
    exact ⟨a, (continuous_fst.tendsto _).comp h⟩
  have sL := fun i : Fin w.left.length => frzVal_spec (x₀ := w.xL i) (hp.2.2.2.2.1 i)
    (fun _ => hp.2.1 i) fun x hx hT => by
      obtain ⟨_, a, _, h⟩ := hlim x hx hT
      exact ⟨a i, ((continuous_apply i).tendsto _).comp
        ((continuous_fst.tendsto _).comp ((continuous_snd.tendsto _).comp h))⟩
  have sR := fun j : Fin w.right.length => frzVal_spec (x₀ := w.xR j) (hp.2.2.2.2.2.1 j)
    (fun _ => hp.2.2.1 j) fun x hx hT => by
      obtain ⟨_, _, a, h⟩ := hlim x hx hT
      exact ⟨a j, ((continuous_apply j).tendsto _).comp
        ((continuous_snd.tendsto _).comp ((continuous_snd.tendsto _).comp h))⟩
  have lW : (mkDrive w T fW fL fR).W = frzVal 0 T fW := frzPath_eq sW.1
  have lL : ∀ i, (mkDrive w T fW fL fR).left w i = frzVal (w.xL i) T (fL i) := fun i => by
    show mkV w T fL fR .left i.val = _
    simp only [mkV, dif_pos i.isLt]
    exact frzPath_eq (sL i).1
  have lR : ∀ j, (mkDrive w T fW fL fR).right w j = frzVal (w.xR j) T (fR j) := fun j => by
    show mkV w T fL fR .right j.val = _
    simp only [mkV, dif_pos j.isLt]
    exact frzPath_eq (sR j).1
  have hagW : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → (mkDrive w T fW fL fR).W t = fW t := fun t ht => by
    rw [lW]; exact sW.2.2.1 t ht
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun t ht => ⟨hagW t ht, fun i => ?_, fun j => ?_⟩⟩
  · rw [lW]; exact sW.1
  · intro s i; exact continuous_mkV w T fL fR s i
  · rintro (_ | _) i hi
    · have h : ¬ i < w.left.length := not_lt.2 (by simpa [Word.atSide, Side.select] using hi)
      show mkV w T fL fR .left i = _
      simp only [mkV, dif_neg h]; rfl
    · have h : ¬ i < w.right.length := not_lt.2 (by simpa [Word.atSide, Side.select] using hi)
      show mkV w T fL fR .right i = _
      simp only [mkV, dif_neg h]; rfl
  · intro t ht
    refine ⟨by rw [lW]; exact sW.2.2.2 t ht, ?_⟩
    rintro (_ | _) i
    · show mkV w T fL fR .left i t = mkV w T fL fR .left i T.toNNReal
      by_cases h : i < w.left.length
      · simp only [mkV, dif_pos h, frzPath_eq (sL ⟨i, h⟩).1]; exact (sL ⟨i, h⟩).2.2.2 t ht
      · simp only [mkV, dif_neg h]; rfl
    · show mkV w T fL fR .right i t = mkV w T fL fR .right i T.toNNReal
      by_cases h : i < w.right.length
      · simp only [mkV, dif_pos h, frzPath_eq (sR ⟨i, h⟩).1]; exact (sR ⟨i, h⟩).2.2.2 t ht
      · simp only [mkV, dif_neg h]; rfl
  · refine InteractingSLE.Sec2.Assembly.isIntegratedSLEPath_congr hp ?_ (fun i => ?_) (fun j => ?_)
      hagW (fun t ht i => ?_) (fun t ht j => ?_) fun _ _ => rfl
    · rw [lW, sW.2.1, hp.1]
    · show (mkDrive w T fW fL fR).left w i 0 = fL i 0
      rw [lL, (sL i).2.1, hp.2.1 i]
    · show (mkDrive w T fW fL fR).right w j 0 = fR j 0
      rw [lR, (sR j).2.1, hp.2.2.1 j]
    · show (mkDrive w T fW fL fR).left w i t = fL i t
      rw [lL]; exact (sL i).2.2.1 t ht
    · show (mkDrive w T fW fL fR).right w j t = fR j t
      rw [lR]; exact (sR j).2.2.1 t ht
  · rw [lL]; exact (sL i).2.2.1 t ht
  · rw [lR]; exact (sR j).2.2.1 t ht

/-! ### Measurability -/

theorem measurable_of_comap {α β γ : Type*} [mα : MeasurableSpace α] {mγ : MeasurableSpace γ}
    {F : β → γ} {g : α → β} (h : Measurable (F ∘ g)) :
    @Measurable α β mα (mγ.comap F) g := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.1 h

/-- Adaptedness before the lifetime survives an almost sure modification before the lifetime,
for a filtration containing the null sets. -/
theorem adaptedBefore_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓖 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {ζ : Ω → ℝ≥0∞} {X X' : ℝ≥0 → Ω → ℝ}
    (hX : InteractingSLE.AdaptedBefore 𝓖 ζ X)
    (hnull : ∀ t (N : Set Ω), MeasurableSet N → P N = 0 → MeasurableSet[𝓖 t] N)
    (hζ : Measurable ζ) (hX' : ∀ t, Measurable (X' t))
    (hag : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → X' t ω = X t ω) :
    InteractingSLE.AdaptedBefore 𝓖 ζ X' := by
  intro t A hA
  have hSm : MeasurableSet[𝓖 t] {ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A} := hX t A hA
  have hS'm : MeasurableSet {ω | (t : ℝ≥0∞) < ζ ω ∧ X' t ω ∈ A} :=
    (measurableSet_lt measurable_const hζ).inter (hX' t hA)
  have hS0 := 𝓖.le t _ hSm
  have hbad : ∀ D : Set Ω, MeasurableSet D →
      (∀ ω ∈ D, (t : ℝ≥0∞) < ζ ω ∧ (X t ω ∈ A ↔ X' t ω ∉ A)) → MeasurableSet[𝓖 t] D := by
    intro D hD hsub
    have hsubset : D ⊆ {ω | ¬ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → X' t ω = X t ω} := by
      intro ω hω hall
      obtain ⟨h1, h2⟩ := hsub ω hω
      rw [hall t h1] at h2
      exact iff_not_self h2
    exact hnull t D hD (measure_mono_null hsubset (ae_iff.1 hag))
  have e : {ω | (t : ℝ≥0∞) < ζ ω ∧ X' t ω ∈ A} =
      ({ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A} \
        ({ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A} \ {ω | (t : ℝ≥0∞) < ζ ω ∧ X' t ω ∈ A})) ∪
      ({ω | (t : ℝ≥0∞) < ζ ω ∧ X' t ω ∈ A} \ {ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A}) := by
    ext ω
    simp only [mem_union, mem_diff, mem_setOf_eq]
    tauto
  rw [e]
  refine (hSm.diff (hbad _ (hS0.diff hS'm) fun ω hω => ?_)).union
    (hbad _ (hS'm.diff hS0) fun ω hω => ?_)
  · simp only [mem_diff, mem_setOf_eq] at hω
    exact ⟨hω.1.1, ⟨fun _ h => hω.2 ⟨hω.1.1, h⟩, fun _ => hω.1.2⟩⟩
  · simp only [mem_diff, mem_setOf_eq] at hω
    exact ⟨hω.1.1, ⟨fun h => absurd ⟨hω.1.1, h⟩ hω.2, fun h => absurd hω.1.2 h⟩⟩

/-! ### The frozen drive of an integrated evolution -/

section DriveOf

variable {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞}

variable (w W VL VR ζ) in
/-- The frozen drive of a sample. -/
def driveOf (ω : Ω) : Drive :=
  mkDrive w (ζ ω) (fun t => W t ω) (fun i t => VL i t ω) (fun j t => VR j t ω)

theorem continuous_driveOf (ω : Ω) :
    Continuous (driveOf w W VL VR ζ ω).W ∧ ∀ s i, Continuous ((driveOf w W VL VR ζ ω).V s i) :=
  ⟨continuous_frzPath 0 (ζ ω) (fun t => W t ω),
    continuous_mkV w (ζ ω) (fun i t => VL i t ω) (fun j t => VR j t ω)⟩

theorem measurable_driveOf_W (hW : InteractingSLE.AdaptedBefore 𝓕 ζ W) :
    Measurable fun ω => (driveOf w W VL VR ζ ω).W :=
  measurable_frzPath hW 0

theorem measurable_driveOf_V (hL : ∀ i, InteractingSLE.AdaptedBefore 𝓕 ζ (VL i))
    (hR : ∀ j, InteractingSLE.AdaptedBefore 𝓕 ζ (VR j)) :
    Measurable fun ω => (driveOf w W VL VR ζ ω).V := by
  refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => ?_
  cases s
  · by_cases hi : i < w.left.length
    · simp only [driveOf, mkDrive, mkV, dif_pos hi]; exact measurable_frzPath (hL ⟨i, hi⟩) _
    · simp only [driveOf, mkDrive, mkV, dif_neg hi]; exact measurable_const
  · by_cases hi : i < w.right.length
    · simp only [driveOf, mkDrive, mkV, dif_pos hi]; exact measurable_frzPath (hR ⟨i, hi⟩) _
    · simp only [driveOf, mkDrive, mkV, dif_neg hi]; exact measurable_const

theorem measurable_driveOf (hW : InteractingSLE.AdaptedBefore 𝓕 ζ W)
    (hL : ∀ i, InteractingSLE.AdaptedBefore 𝓕 ζ (VL i))
    (hR : ∀ j, InteractingSLE.AdaptedBefore 𝓕 ζ (VR j)) :
    Measurable (driveOf w W VL VR ζ) := by
  have hζm : Measurable ζ := InteractingSLE.Sec2.Assembly.measurable_lifetime hW
  have hdec : Measurable fun ω => decide (Continuous (driveOf w W VL VR ζ ω).W ∧
      ∀ s i, Continuous ((driveOf w W VL VR ζ ω).V s i)) := by
    have e : (fun ω => decide (Continuous (driveOf w W VL VR ζ ω).W ∧
        ∀ s i, Continuous ((driveOf w W VL VR ζ ω).V s i))) = fun _ => true :=
      funext fun ω => decide_eq_true (continuous_driveOf ω)
    rw [e]; exact measurable_const
  refine measurable_of_comap ?_
  exact ((measurable_driveOf_W hW).prodMk
    ((measurable_driveOf_V hL hR).prodMk ((show Measurable fun ω => (driveOf w W VL VR ζ ω).life
      from hζm).prodMk hdec)))

theorem evolves_driveOf {k : ℝ} (hk : 0 < k) {P : Measure Ω} [hP : IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ}
    (hE : InteractingSLE.IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ) :
    Evolves k w P (InteractingSLE.usualAugmentation 𝓕 P) (driveOf w W VL VR ζ) B ∧
      ∀ᵐ ω ∂P, (driveOf w W VL VR ζ ω).frozen w := by
  have hζm : Measurable ζ := InteractingSLE.Sec2.Assembly.measurable_lifetime hE.2.1
  have hgood : ∀ᵐ ω ∂P, Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω) (fun i t => VL i t ω)
      (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  have hVm := measurable_driveOf_V (W := W) hE.2.2.1 hE.2.2.2.1
  have hVsi : ∀ s i r, Measurable fun ω => (driveOf w W VL VR ζ ω).V s i r := fun s i r =>
    (measurable_pi_apply r).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp hVm))
  have hWr : ∀ r, Measurable fun ω => (driveOf w W VL VR ζ ω).W r := fun r =>
    (measurable_pi_apply r).comp (measurable_driveOf_W (VL := VL) (VR := VR) hE.2.1)
  have hE𝓖 := InteractingSLE.Ito.isIntegratedSLEEvolution_usualAugmentation hE
  have hnull : ∀ t (N : Set Ω), MeasurableSet N → P N = 0 →
      MeasurableSet[InteractingSLE.usualAugmentation 𝓕 P t] N :=
    fun t N hN h0 => InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hN h0 t
  have aW : InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation 𝓕 P) ζ
      (fun t ω => (driveOf w W VL VR ζ ω).W t) :=
    adaptedBefore_congr hE𝓖.2.1 hnull hζm hWr (hgood.mono fun ω hω t ht => (hω.2.2 t ht).1)
  have aL : ∀ i, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation 𝓕 P) ζ
      (fun t ω => (driveOf w W VL VR ζ ω).left w i t) := fun i =>
    adaptedBefore_congr (hE𝓖.2.2.1 i) hnull hζm (fun t => hVsi .left i.val t)
      (hgood.mono fun ω hω t ht => (hω.2.2 t ht).2.1 i)
  have aR : ∀ j, InteractingSLE.AdaptedBefore (InteractingSLE.usualAugmentation 𝓕 P) ζ
      (fun t ω => (driveOf w W VL VR ζ ω).right w j t) := fun j =>
    adaptedBefore_congr (hE𝓖.2.2.2.1 j) hnull hζm (fun t => hVsi .right j.val t)
      (hgood.mono fun ω hω t ht => (hω.2.2 t ht).2.2 j)
  have hpath : ∀ᵐ ω ∂P, InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR
      (driveOf w W VL VR ζ ω).W (fun i => (driveOf w W VL VR ζ ω).left w i)
      (fun j => (driveOf w W VL VR ζ ω).right w j) (fun t => B t ω) (ζ ω) :=
    hgood.mono fun ω hω => hω.2.1
  exact ⟨⟨hP, hE𝓖.1, aW, aL, aR, hpath⟩, hgood.mono fun ω hω => hω.1⟩

end DriveOf

/-- **A measurable frozen drive that evolves**: continuous paths for every sample, frozen after
the lifetime almost surely. -/
theorem exists_frozen_drive {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → Drive),
      Measurable X ∧ (∃ F B, Evolves k w P F X B) ∧
      (∀ ω, Continuous (X ω).W ∧ ∀ s i, Continuous ((X ω).V s i)) ∧
      ∀ᵐ ω ∂P, (X ω).frozen w := by
  obtain ⟨Ω, mΩ, P, hP, 𝓕, W, VL, VR, B, ζ, hE⟩ :=
    InteractingSLE.exists_isIntegratedSLEEvolution hk w.xL w.xR w.ρL w.ρR hw
  haveI := hP
  exact ⟨Ω, mΩ, P, driveOf w W VL VR ζ,
    measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1,
    ⟨InteractingSLE.usualAugmentation 𝓕 P, B, (evolves_driveOf hk hE).1⟩,
    continuous_driveOf, (evolves_driveOf hk hE).2⟩

/-! ### The stage law from the generating-trace step -/

/-- **The generating-trace step**: a measurable evolving drive, frozen almost surely, carries a
measurable continuous trace that generates it almost surely (IG I, Theorem 1.3 on the frozen drive). -/
def TraceStep (k : ℝ) (w : Word) : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (X : Ω → Drive)
    (B : ℝ≥0 → Ω → ℝ), Measurable X → Evolves k w P F X B → (∀ᵐ ω ∂P, (X ω).frozen w) →
    ∃ η : Ω → ℝ≥0 → ℂ, Measurable η ∧ (∀ ω, Continuous (η ω)) ∧
      ∀ᵐ ω ∂P, Stage.generated { toDrive := X ω, η := η ω }

theorem exists_isStageLaw_of_traceStep {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered)
    (h : TraceStep k w) : ∃ μ, IsStageLaw k w μ := by
  obtain ⟨Ω, mΩ, P, X, hXm, ⟨F, B, hEv⟩, -, hfrz⟩ := exists_frozen_drive hk hw
  obtain ⟨η, hηm, hηc, hgen⟩ := h Ω mΩ P F X B hXm hEv hfrz
  let Y : Ω → Stage := fun ω => { toDrive := X ω, η := η ω }
  have hYm : Measurable Y := by
    refine measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hXm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (hηc ω)
  refine ⟨P.map Y, ⟨Ω, mΩ, P⟩, Y, ⟨hYm, ⟨F, B, hEv⟩, ?_⟩, hYm.aemeasurable, rfl⟩
  filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩

theorem isProbabilityMeasure_of_isStageLaw {k : ℝ} {w : Word} {μ : Measure Stage}
    (h : IsStageLaw k w μ) : IsProbabilityMeasure μ := by
  obtain ⟨e, X, ⟨-, ⟨F, B, hP, -⟩, -⟩, -, rfl⟩ := h
  haveI := hP
  infer_instance

theorem isProbabilityMeasure_stageLaw_of_traceStep {k : ℝ} {w : Word} (hk : 0 < k)
    (hw : w.ordered) (h : TraceStep k w) : IsProbabilityMeasure (stageLaw k w) :=
  isProbabilityMeasure_of_isStageLaw (Classical.epsilon_spec (exists_isStageLaw_of_traceStep hk hw h))

/-- The image of a probability law is a probability law (no measurability is needed here). -/
theorem isProbabilityMeasure_chordal_of_stageLaw {k : ℝ} {w : Word}
    (h : IsProbabilityMeasure (stageLaw k w)) : IsProbabilityMeasure (chordal k w) := by
  haveI := h
  unfold chordal
  infer_instance

theorem isProbabilityMeasure_chordal_of_traceStep {k : ℝ} {w : Word} (hk : 0 < k)
    (hw : w.ordered) (h : TraceStep k w) : IsProbabilityMeasure (chordal k w) :=
  isProbabilityMeasure_chordal_of_stageLaw (isProbabilityMeasure_stageLaw_of_traceStep hk hw h)

/-! ### The generating-trace step -/

/-- Continuous regularization of a complex path, through its real and imaginary parts. -/
def creg (f : ℝ≥0 → ℂ) (t : ℝ≥0) : ℂ :=
  (reg (fun u => (f u).re) t : ℂ) + (reg (fun u => (f u).im) t : ℂ) * Complex.I

theorem continuous_creg (f : ℝ≥0 → ℂ) : Continuous (creg f) :=
  (Complex.continuous_ofReal.comp (continuous_reg _)).add
    ((Complex.continuous_ofReal.comp (continuous_reg _)).mul continuous_const)

theorem creg_eq {f : ℝ≥0 → ℂ} (hf : Continuous f) : creg f = f := by
  have h1 : Continuous fun u => (f u).re := Complex.continuous_re.comp hf
  have h2 : Continuous fun u => (f u).im := Complex.continuous_im.comp hf
  funext t
  simp only [creg, reg_eq h1, reg_eq h2]
  exact Complex.re_add_im (f t)

theorem measurable_creg {Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℂ}
    (hX : ∀ s, Measurable (X s)) : Measurable fun ω => creg fun u => X u ω := by
  refine measurable_pi_iff.2 fun t => ?_
  have hr := (measurable_pi_apply t).comp
    (measurable_reg (X := fun u ω => (X u ω).re) fun s => Complex.measurable_re.comp (hX s))
  have hi := (measurable_pi_apply t).comp
    (measurable_reg (X := fun u ω => (X u ω).im) fun s => Complex.measurable_im.comp (hX s))
  exact (Complex.measurable_ofReal.comp hr).add ((Complex.measurable_ofReal.comp hi).mul_const _)

/-- The trace read off the driver of a drive: Leo's Borel reconstruction, regularized. -/
def ctrace (a : Drive) : ℝ≥0 → ℂ := creg (InteractingSLE.LP.drivingTrace (a.life, a.W)).2

theorem im_fwdMapInv_nonneg (W : ℝ → ℝ) (t : ℝ) (z : ℂ) :
    0 ≤ (QuantumZipper.fwdMapInv W t z).im := by
  unfold QuantumZipper.fwdMapInv
  split_ifs with h
  · exact le_of_lt (show 0 < (h.choose).im from h.choose_spec.1.1.1)
  · simp

/-- A generating trace stays in the closed upper half plane up to its lifetime. -/
theorem im_nonneg_of_isGeneratingTrace {w : ℝ≥0 → ℝ} {T : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace w T η) (hw : ContinuousOn w {s | (s : ℝ≥0∞) < T})
    (hw0 : w 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ T) : 0 ≤ (η t).im := by
  have hlt : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → 0 ≤ (η s).im := fun s hs =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (hη.tendsto_fwdMapInv_mul_I hw hw0 hs))
      (Eventually.of_forall fun y => im_fwdMapInv_nonneg _ _ _)
  rcases ht.lt_or_eq with ht | ht
  · exact hlt t ht
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0, hη.1]; simp
  have hpos : 0 < t := pos_iff_ne_zero.2 h0
  have hlim : Tendsto (fun n => dB n t) atTop (𝓝[{s : ℝ≥0 | (s : ℝ≥0∞) ≤ T}] t) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_dB hpos).mono_right nhdsWithin_le_nhds,
      Eventually.of_forall fun n => by
        show ((dB n t : ℝ≥0) : ℝ≥0∞) ≤ T
        rw [← ht]; exact ENNReal.coe_le_coe.2 (dB_lt hpos n).le⟩
  have hc := (Complex.continuous_im.tendsto _).comp
    ((hη.2.1 t (show (t : ℝ≥0∞) ≤ T from ht.le)).tendsto.comp hlim)
  refine ge_of_tendsto hc (Eventually.of_forall fun n => ?_)
  show 0 ≤ (η (dB n t)).im
  exact hlt _ (by rw [← ht]; exact ENNReal.coe_lt_coe.2 (dB_lt hpos n))

/-- **The trace read off the driver generates the drive**, given a generating trace of Theorem 1.3. -/
theorem generated_ctrace {a : Drive} {η₀ : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace a.W a.life η₀) (hw : Continuous a.W) (hw0 : a.W 0 = 0)
    (hinf : a.life = ⊤ → Tendsto (fun t => ‖η₀ t‖) atTop atTop) :
    Stage.generated { toDrive := a, η := ctrace a } := by
  have hdt : (InteractingSLE.LP.drivingTrace (a.life, a.W)).2 =
      fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal :=
    congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq hη hw.continuousOn hw0 fun _ _ => rfl)
  have hag : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → η₀ (min (t : ℝ≥0∞) a.life).toNNReal = η₀ t :=
    fun t ht => by rw [min_eq_left ht, ENNReal.toNNReal_coe]
  have hcont : Continuous fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal := by
    rcases eq_or_ne a.life ⊤ with htop | htop
    · have e : (fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal) = η₀ :=
        funext fun t => hag t (by rw [htop]; exact le_top)
      rw [e]
      exact continuousOn_univ.1 (hη.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ a.life by
        rw [htop]; exact le_top)
    · obtain ⟨x, hx⟩ : ∃ x : ℝ≥0, (x : ℝ≥0∞) = a.life := ⟨a.life.toNNReal, ENNReal.coe_toNNReal htop⟩
      have e : (fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal) = fun t => η₀ (min t x) :=
        funext fun t => by
          rcases le_total t x with h | h
          · rw [← hx, min_eq_left (ENNReal.coe_le_coe.2 h), min_eq_left h, ENNReal.toNNReal_coe]
          · rw [← hx, min_eq_right (ENNReal.coe_le_coe.2 h), min_eq_right h, ENNReal.toNNReal_coe]
      rw [e]
      exact hη.2.1.comp_continuous (continuous_id.min continuous_const) fun t =>
        show ((min t x : ℝ≥0) : ℝ≥0∞) ≤ a.life by
          rw [← hx]; exact ENNReal.coe_le_coe.2 (min_le_right t x)
  have hη' : ctrace a = fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal := by
    unfold ctrace; rw [hdt]; exact creg_eq hcont
  show InteractingSLE.IsGeneratingTrace a.W a.life (ctrace a) ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → 0 ≤ (ctrace a t).im) ∧
    (∀ t : ℝ≥0, a.life ≤ (t : ℝ≥0∞) → ctrace a t = ctrace a a.life.toNNReal) ∧
    (a.life = ⊤ → Tendsto (pt ∘ ctrace a) atTop (𝓝 pole))
  rw [hη']
  refine ⟨⟨?_, ?_, fun t ht => ?_⟩, fun t ht => ?_, fun t ht => ?_, fun htop => ?_⟩
  · show η₀ (min ((0 : ℝ≥0) : ℝ≥0∞) a.life).toNNReal = 0
    rw [hag 0 (by simp), hη.1]
  · exact hη.2.1.congr fun t ht => hag t ht
  · have e : (fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal) '' Icc 0 t = η₀ '' Icc 0 t :=
      Set.image_congr fun s hs => hag s ((ENNReal.coe_le_coe.2 hs.2).trans ht.le)
    rw [e]; exact hη.2.2 t ht
  · show 0 ≤ (η₀ (min (t : ℝ≥0∞) a.life).toNNReal).im
    rw [hag t ht]; exact im_nonneg_of_isGeneratingTrace hη hw.continuousOn hw0 ht
  · show η₀ (min (t : ℝ≥0∞) a.life).toNNReal =
      η₀ (min ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) a.life).toNNReal
    have htop : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
    rw [min_eq_right ht, ENNReal.coe_toNNReal htop, min_self]
  · have e : (pt ∘ fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal) =
        ((↑) : ℂ → OnePoint ℂ) ∘ η₀ := funext fun t => by
      simp only [Function.comp_apply, pt]
      rw [hag t (by rw [htop]; exact le_top)]
    rw [e]
    have h1 : Tendsto η₀ atTop (Filter.coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.1 (hinf htop)
    exact OnePoint.tendsto_coe_infty.comp h1

/-- **The generating-trace step** (IG I, Theorem 1.3, with the trace read measurably off the driver). -/
theorem traceStep {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) : TraceStep k w := by
  intro Ω mΩ P F X B hXm hEv hfrz
  haveI := hEv.1
  have hF : Measurable fun ω => ((X ω).W, (X ω).V, (X ω).life,
      decide (Continuous (X ω).W ∧ ∀ s i, Continuous ((X ω).V s i))) :=
    (comap_measurable (m := inferInstance) fun a : Drive => (a.W, a.V, a.life,
      decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)))).comp hXm
  have hWm : Measurable fun ω => (X ω).W := measurable_fst.comp hF
  have hlm : Measurable fun ω => (X ω).life :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hF))
  have hdt : Measurable fun ω => (InteractingSLE.LP.drivingTrace ((X ω).life, (X ω).W)).2 :=
    measurable_snd.comp (InteractingSLE.LP.measurable_drivingTrace.comp (hlm.prodMk hWm))
  refine ⟨fun ω => ctrace (X ω), measurable_creg fun s => (measurable_pi_apply s).comp hdt,
    fun ω => continuous_creg _, ?_⟩
  have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hEv.2) hk hw
  filter_upwards [h13, hfrz, hEv.2.2.2.2.2] with ω h1 h2 h3
  obtain ⟨-, η₀, hη, hinf⟩ := h1
  exact generated_ctrace hη h2.1 h3.1 hinf

/-! ### The stage law -/

theorem exists_isStageLaw {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) : ∃ μ, IsStageLaw k w μ :=
  exists_isStageLaw_of_traceStep hk hw (traceStep hk hw)

theorem isProbabilityMeasure_stageLaw {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    IsProbabilityMeasure (stageLaw k w) :=
  isProbabilityMeasure_stageLaw_of_traceStep hk hw (traceStep hk hw)

theorem isProbabilityMeasure_chordal {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.ordered) :
    IsProbabilityMeasure (chordal k w) :=
  isProbabilityMeasure_chordal_of_traceStep hk hw (traceStep hk hw)

end IGBlueprint.Lib.StageLaw
