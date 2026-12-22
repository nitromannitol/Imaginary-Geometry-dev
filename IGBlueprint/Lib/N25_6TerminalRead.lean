import IGBlueprint.Lib.N25_6MeasurableTurn
import IGBlueprint.Lib.N25_6LaunchPair

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Read a lift at any proper compact prefix of a unit-time path. -/
def readPathArg (V : ℝ→ℂ) (a t : ℝ) : ℝ :=
  a+readTurn (fun u=>V (t*u))

theorem readPathArg_eq {V : ℝ→ℂ} {B : ℝ→ℝ} {t : ℝ}
    (ht : 0≤t) (hB : ContinuousOn B (Icc 0 t))
    (hArg : ∀ u∈Icc 0 t,ArgOf (B u) (V u)) :
    readPathArg V (B 0) t=B t := by
  have hm : MapsTo (fun u:ℝ=>t*u) (Icc 0 1) (Icc 0 t) := by
    intro u hu
    exact ⟨mul_nonneg ht hu.1,by simpa using mul_le_mul_of_nonneg_left hu.2 ht⟩
  have h := readTurn_eq (hB.comp (continuous_const.mul continuous_id).continuousOn hm)
    (fun u hu=>hArg _ (hm hu))
  unfold readPathArg
  have h' : readTurn (fun u=>V (t*u))=_ := h
  rw [h']
  simp only [Function.comp_apply,Pi.mul_apply,id_eq,mul_one,mul_zero]
  ring

/-- The deterministic time fraction lies strictly below the receiving
time, approaching it through compact prefixes. -/
def terminalFraction (n : ℕ) : ℝ := 1-1/(n+2:ℝ)

theorem terminalFraction_mem (n : ℕ) : terminalFraction n∈Ioo (0:ℝ) 1 := by
  have hn : (1:ℝ)<n+2:=by have := (Nat.cast_nonneg n : (0:ℝ)≤n); linarith
  unfold terminalFraction
  exact ⟨sub_pos.2 ((div_lt_one (by positivity)).2 hn),sub_lt_self _ (by positivity)⟩

theorem terminalFraction_tendsto : Tendsto terminalFraction atTop (𝓝[<] (1:ℝ)) := by
  have hden : Tendsto (fun n:ℕ=>(n:ℝ)+2) atTop atTop := tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall fun n=>(terminalFraction_mem n).2⟩
  have h : Tendsto (fun n:ℕ=>1/((n:ℝ)+2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hden
  have h2 := (tendsto_const_nhds (x:= (1:ℝ))).sub h
  rw [sub_zero] at h2
  exact h2

/-- Absolute terminal angle from two sampled reciprocal path arguments
and the physical receiving secant. The exterior phase at the receiving
point is a function of the stopped old record alone. -/
def terminalAngleRead (C W : ℝ) (V η : ℝ→ℂ) (x : ℝ) :=
  C-2*readPathArg V W 1+
    readTerminal (fun n=>readPathArg (fun u=>V 1-V u)
      (launchSecantArg W (V 0) (V 1)) (terminalFraction n)-
      Complex.arg ((x:ℂ)-η (terminalFraction n)))

theorem measurable_terminalAngleRead {Ω : Type} [MeasurableSpace Ω]
    {C W : Ω→ℝ} {V η : Ω→ℝ→ℂ} {x : Ω→ℝ}
    (hC : Measurable C) (hW : Measurable W) (hx : Measurable x)
    (hV : ∀ t,Measurable (fun ω=>V ω t))
    (hη : ∀ t,Measurable (fun ω=>η ω t)) :
    Measurable (fun ω=>terminalAngleRead (C ω) (W ω) (V ω) (η ω) (x ω)) := by
  have hp (t:ℝ) : Measurable (fun ω=>readPathArg (V ω) (W ω) t) :=
    hW.add (measurable_readTurn (fun u=>hV (t*u)))
  have hLaunch : Measurable (fun ω=>launchSecantArg (W ω) (V ω 0) (V ω 1)) := by
    unfold launchSecantArg
    exact (hW.add measurable_const).add (Complex.measurable_arg.comp
      (((hV 1).sub (hV 0)).div (measurable_const.mul (hV 0))))
  have hB (t:ℝ) : Measurable (fun ω=>readPathArg (fun u=>V ω 1-V ω u)
      (launchSecantArg (W ω) (V ω 0) (V ω 1)) t) :=
    hLaunch.add (measurable_readTurn (fun u=>(hV 1).sub (hV (t*u))))
  unfold terminalAngleRead
  exact (hC.sub (measurable_const.mul (hp 1))).add (measurable_readTerminal
    (fun n=> (hB (terminalFraction n)).sub (Complex.measurable_arg.comp
      ((Complex.measurable_ofReal.comp hx).sub (hη (terminalFraction n))))))

/-- The chart-free read is exactly the absolutely calibrated physical
receiving derivative limit when a genuine finite chart is available. -/
theorem terminalAngleRead_eq {C W T : ℝ} {V η : ℝ→ℂ} {x : ℝ}
    {δ B : ℝ→ℝ}
    (hδ : ContinuousOn δ (Icc 0 1)) (hδa : ∀ t∈Icc 0 1,ArgOf (δ t) (V t))
    (hδ0 : δ 0=W)
    (hB : ContinuousOn B (Ico 0 1))
    (hBa : ∀ t∈Ico 0 1,ArgOf (B t) (V 1-V t))
    (hB0 : B 0=launchSecantArg W (V 0) (V 1))
    (hT : Tendsto (fun t=>B t-Complex.arg ((x:ℂ)-η t)) (𝓝[<] 1) (𝓝 T)) :
    terminalAngleRead C W V η x=C-2*δ 1+T := by
  have hδread := readPathArg_eq zero_le_one hδ hδa
  rw [hδ0] at hδread
  have hBread (n:ℕ) : readPathArg (fun u=>V 1-V u)
      (launchSecantArg W (V 0) (V 1)) (terminalFraction n)=B (terminalFraction n) := by
    have ht := terminalFraction_mem n
    have hsub : Icc 0 (terminalFraction n)⊆Ico 0 1 := fun u hu=>⟨hu.1,hu.2.trans_lt ht.2⟩
    rw [←hB0]
    exact readPathArg_eq ht.1.le (hB.mono hsub) (fun u hu=>hBa u (hsub hu))
  unfold terminalAngleRead readTerminal
  rw [hδread]
  congr 1
  apply Tendsto.limUnder_eq
  exact (hT.comp terminalFraction_tendsto).congr (fun n=>by rw [hBread n];rfl)

/-- The sampling reads only the closed unit interval. -/
theorem readPathArg_congr {V V' : ℝ→ℂ} (he : EqOn V V' (Icc 0 1))
    (a : ℝ) {t : ℝ} (ht : t∈Icc 0 1) :
    readPathArg V a t=readPathArg V' a t := by
  unfold readPathArg readTurn
  congr 1
  refine congrArg (fun f : ℕ→ℝ=>limUnder atTop f) (funext fun n=>?_)
  unfold sampledTurn
  apply Finset.sum_congr rfl
  intro j hj
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt (Finset.mem_range.1 hj)
  have hm (i:ℕ) (hi:i≤n) : t*(i/(n:ℝ))∈Icc 0 1 := by
    refine ⟨mul_nonneg ht.1 (by positivity),?_⟩
    have hdiv : (i:ℝ)/n≤1:=(div_le_one hn).2 (by exact_mod_cast hi)
    exact (mul_le_mul_of_nonneg_left hdiv ht.1).trans (by simpa using ht.2)
  dsimp only
  rw [he (hm _ (Finset.mem_range.1 hj)),he (hm _ (Finset.mem_range.1 hj).le)]

theorem terminalAngleRead_congr {V V' η η' : ℝ→ℂ}
    (hV : EqOn V V' (Icc 0 1)) (hη : EqOn η η' (Icc 0 1)) (C W x : ℝ) :
    terminalAngleRead C W V η x=terminalAngleRead C W V' η' x := by
  have h0 : (0:ℝ)∈Icc 0 1:=by norm_num
  have h1 : (1:ℝ)∈Icc 0 1:=by norm_num
  unfold terminalAngleRead
  rw [readPathArg_congr hV W h1]
  congr 1
  unfold readTerminal
  congr 1
  funext n
  have hn : terminalFraction n∈Icc 0 1:=Ioo_subset_Icc_self (terminalFraction_mem n)
  have hVsec : EqOn (fun u=>V 1-V u) (fun u=>V' 1-V' u) (Icc 0 1) := by
    intro u hu
    change V 1-V u=V' 1-V' u
    rw [hV h1,hV hu]
  rw [readPathArg_congr hVsec _ hn,hV h0,hV h1,hη hn]

end IGBlueprint.Lib.N25_6
