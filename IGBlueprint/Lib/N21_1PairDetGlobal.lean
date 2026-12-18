import IGBlueprint.Lib.N21_1PairBoundedSegment
import IGBlueprint.Lib.N21_1PairKilled

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

def wordRawStart (a : CircleWord) : RawState a := (a.w,a.v)

/-- Coherent segments reaching each successive integer clock unless
their terminal state is already killed. -/
structure DetGlobalChain (q μ : ℝ) (a : CircleWord) (B : Angle) where
  X : ℕ → Radial
  τ : ℕ → ℝ≥0
  frozen : ∀ n,(X n).frozen a
  through : ∀ n,RawThrough q μ a B (wordRawStart a) (X n) (τ n)
  reach : ∀ n,τ n=(n:ℝ≥0)+1 ∨ ((X n).atCut a (τ n)).killed
  mono : Monotone τ
  agree : ∀ n m,n ≤ m → ∀ t ≤ τ n,(X n).W t=(X m).W t ∧ ∀ i,(X n).V i t=(X m).V i t

namespace DetGlobalChain

variable {q μ : ℝ} {a : CircleWord} {B : Angle} (D : DetGlobalChain q μ a B)

def life : ℝ≥0∞ := ⨆ n : ℕ,(D.τ n:ℝ≥0∞)

theorem terminal_stable {n : ℕ} (hn : ((D.X n).atCut a (D.τ n)).killed)
    {m : ℕ} (hnm : n ≤ m) : D.τ m=D.τ n := by
  apply le_antisymm ?_ (D.mono hnm)
  by_contra h
  have ht : D.τ n<D.τ m := lt_of_not_ge h
  have he := D.agree n m hnm (D.τ n) le_rfl
  have hcut : (D.X n).atCut a (D.τ n)=(D.X m).atCut a (D.τ n) :=
    cutWord_eq_of_state_eq he.1 he.2
  exact ((D.through m) (D.τ n) ht.le).2.1 ht (hcut ▸ hn)

theorem exists_final_radial :
    ∃ R : Radial, R.solves q μ a B ∧ R.life=D.life ∧
      (∀ t,Tendsto (fun n => (D.X n).W (min t (D.τ n))) atTop (𝓝 (R.W t))) ∧
      (∀ i t,Tendsto (fun n => (D.X n).V i (min t (D.τ n))) atTop (𝓝 (R.V i t))) := by
  by_cases he : ∃ n, ((D.X n).atCut a (D.τ n)).killed
  · obtain ⟨n,hn⟩ := he
    let T := D.τ n
    let R : Radial := ⟨fun t => (D.X n).W (min t T),fun i t => (D.X n).V i (min t T),(T:ℝ≥0∞)⟩
    have hLife : D.life=(T:ℝ≥0∞) := by
      unfold life
      refine le_antisymm (iSup_le fun m => ENNReal.coe_le_coe.2 ?_) (le_iSup (fun m => (D.τ m:ℝ≥0∞)) n)
      rcases le_total m n with hm|hm
      · exact D.mono hm
      · exact (D.terminal_stable hn hm).le
    have hR : R.frozen a := by
      refine ⟨(D.frozen n).1.comp (continuous_id.min continuous_const),
        fun i => ((D.frozen n).2.1 i).comp (continuous_id.min continuous_const),fun i hi => ?_,fun t ht => ?_⟩
      · funext t
        simp [R,(D.frozen n).2.2.1 i hi]
      · have ht' : T ≤ t := ENNReal.coe_le_coe.1 ht
        simp [R,min_eq_right ht']
    have hEq (t : ℝ≥0) (ht : t ≤ T) : (D.X n).W t=R.W t ∧ ∀ i,(D.X n).V i t=R.V i t := by
      simp [R,min_eq_left ht]
    have hthrough : RawThrough q μ a B (wordRawStart a) R T := (D.through n).congr_on hEq
    have hK : (R.atCut a T).killed := (cutWord_eq_of_state_eq (a := a) (hEq T le_rfl).1
      (hEq T le_rfl).2) ▸ hn
    have hS : R.solves q μ a B := by
      refine ⟨hR,fun t ht => ?_⟩
      have ht' : t ≤ T := ENNReal.coe_le_coe.1 ht
      obtain ⟨ho,hk,hf,hw⟩ := hthrough t ht'
      refine ⟨ho,⟨fun h => ?_,fun h => ?_⟩,hf,hw⟩
      · have htEq : t=T := le_antisymm ht' (le_of_not_gt fun hlt => hk hlt h)
        exact congrArg (fun t : ℝ≥0 => (t:ℝ≥0∞)) htEq
      · have htEq : t=T := ENNReal.coe_inj.1 h
        rw [htEq]
        exact hK
    refine ⟨R,hS,hLife.symm,fun t => ?_,fun i t => ?_⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [D.terminal_stable hn hm]
      exact (D.agree n m hm _ (min_le_right _ _)).1
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with m hm
      rw [D.terminal_stable hn hm]
      exact (D.agree n m hm _ (min_le_right _ _)).2 i
  · have hτ (n : ℕ) : D.τ n=(n:ℝ≥0)+1 := (D.reach n).resolve_right (fun h => he ⟨n,h⟩)
    have hAbove (t : ℝ≥0) : ∃ n,t < D.τ n := by
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact ⟨n,by rw [hτ]; exact hn.trans_le le_self_add⟩
    let k (t : ℝ≥0) := Classical.choose (hAbove t)
    have hk (t : ℝ≥0) : t < D.τ (k t) := Classical.choose_spec (hAbove t)
    let R : Radial := ⟨fun t => (D.X (k t)).W t,fun i t => (D.X (k t)).V i t,⊤⟩
    have hAgree (n : ℕ) (t : ℝ≥0) (ht : t ≤ D.τ n) :
        R.W t=(D.X n).W t ∧ ∀ i,R.V i t=(D.X n).V i t := by
      rcases le_total (k t) n with h|h
      · exact D.agree (k t) n h t (hk t).le
      · have hh := D.agree n (k t) h t ht
        exact ⟨hh.1.symm,fun i => (hh.2 i).symm⟩
    have hcontW : Continuous R.W := continuous_iff_continuousAt.2 fun t => by
      apply (D.frozen (k t)).1.continuousAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (hk t)] with u hu
      exact (hAgree (k t) u hu.le).1
    have hcontV (i : ℕ) : Continuous (R.V i) := continuous_iff_continuousAt.2 fun t => by
      apply ((D.frozen (k t)).2.1 i).continuousAt.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (hk t)] with u hu
      exact (hAgree (k t) u hu.le).2 i
    have hR : R.frozen a := by
      refine ⟨hcontW,hcontV,fun i hi => ?_,fun t ht => ?_⟩
      · funext t
        change (D.X (k t)).V i t=0
        rw [(D.frozen (k t)).2.2.1 i hi]
      · exact (ENNReal.coe_ne_top (top_unique ht)).elim
    have hS : R.solves q μ a B := by
      refine ⟨hR,fun t _ => ?_⟩
      have hpre := (D.through (k t)).restrict_prefix (hk t)
      have hp := hpre.congr_on fun u hu => ⟨(hAgree (k t) u (hu.trans (hk t).le)).1.symm,
        fun i => ((hAgree (k t) u (hu.trans (hk t).le)).2 i).symm⟩
      obtain ⟨ho,hK,hf,hw⟩ := hp t le_rfl
      exact ⟨ho,⟨fun h => (hK h).elim,fun h => (ENNReal.coe_ne_top h).elim⟩,hf,hw⟩
    have hLife : D.life=⊤ := by
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro t
      obtain ⟨n,hn⟩ := hAbove t
      exact (ENNReal.coe_le_coe.2 hn.le).trans (le_iSup (fun n => (D.τ n:ℝ≥0∞)) n)
    refine ⟨R,hS,hLife.symm,fun t => ?_,fun i t => ?_⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (k t)] with m hm
      have ht := (hk t).le.trans (D.mono hm)
      rw [min_eq_left ht]
      exact (hAgree m t ht).1
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (k t)] with m hm
      have ht := (hk t).le.trans (D.mono hm)
      rw [min_eq_left ht]
      exact (hAgree m t ht).2 i

end DetGlobalChain

end IGBlueprint.Lib.N21_1Pair
