import IGBlueprint.Lib.N20_2Restart
import IGBlueprint.Lib.N20_2WinC
import IGBlueprint.Lib.SemimartStop
import QuantumZipper.Proofs.Probability.Williams.MarkovHit

/-!
# Node 20.2: the flow screen at a contact of a local evolution

A local evolution of the word with one mark of weight `ρ` at `x > 0` with a good stop is continued
to an integrated evolution (`exists_continuation_of_stop`). At a stopping time `σ` at which the
mark meets the driver before the horizon, the word seen from the driver is the word with the
mark at `0⁺`, so the restart (`ae_flowScreen_restart`) gives the flow screen of the driver
restarted at `σ`, up to the horizon.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.LawUnique
open InteractingSLE.Sec7.RandRestart

/-- **The flow screen at a contact of a local evolution with a good stop.** Let `σ` be a stopping
time of the augmented filtration and `A₀ ∈ 𝓕_σ` an event on which `σ` is before the horizon and
the mark is at the driver at `σ`. Almost surely on `A₀`, every continuous driver agreeing with
`W_{σ+·} - W_σ` before some `L ≤ τ - σ` has the flow screen up to `L`. -/
theorem ae_screen_of_stop {q ρ x : ℝ} (hq : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓘 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (Word.one .right x ρ).left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin (Word.one .right x ρ).right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {τ : Ω → ℝ≥0∞}
    (hE : Sec2.IsSLEEvolutionUpTo q (Word.one .right x ρ).xL (Word.one .right x ρ).xR
      (Word.one .right x ρ).ρL (Word.one .right x ρ).ρR Q 𝓘 W VL VR B τ)
    {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (usualAugmentation 𝓘 Q) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂Q, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂Q, Sec2.Assembly2.GoodWord (Word.one .right x ρ).ρL (Word.one .right x ρ).ρR
      (Sec2.Assembly2.contWord W VL VR T ω))
    (h0 : 0 < (Word.one .right x ρ).right.length)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime (usualAugmentation 𝓘 Q) fun ω => (σ ω : WithTop ℝ≥0))
    {A₀ : Set Ω} (hA₀ : MeasurableSet[hσ.measurableSpace] A₀)
    (hA₀τ : ∀ ω ∈ A₀, (σ ω : ℝ≥0∞) < τ ω ∧ VR ⟨0, h0⟩ (σ ω) ω = W (σ ω) ω) :
    ∀ᵐ ω ∂Q, ω ∈ A₀ → ∀ g : ℝ≥0 → ℝ, Continuous g → ∀ L : ℝ≥0∞, L ≤ τ ω - σ ω →
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < L → W (σ ω + t) ω - W (σ ω) ω = g t) → FlowScreen g L := by
  obtain ⟨𝓖, W₀, VL₀, VR₀, B₀, ζ₀, hG, hag, h𝓖⟩ :=
    exists_continuation_of_stop (by linarith) hE hT hT0 hTτ hgood
  subst h𝓖
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hag)
  have hNc : ∀ ω, ω ∉ N → τ ω ≤ ζ₀ ω ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ ω →
      W t ω = W₀ t ω ∧ (∀ i, VL i t ω = VL₀ i t ω) ∧ ∀ j, VR j t ω = VR₀ j t ω :=
    fun ω hω => not_not.1 fun h => hω (hNsub h)
  have hN𝓖 : ∀ t, MeasurableSet[usualAugmentation 𝓘 Q t] N := fun t =>
    Ito.measurableSet_usualAugmentation_of_null hNm hN0 t
  set A := A₀ ∩ Nᶜ with hAdef
  have hA : MeasurableSet[hσ.measurableSpace] A :=
    hA₀.inter ((hσ.measurableSet _).2
      ⟨(le_iSup (fun t => (usualAugmentation 𝓘 Q t : MeasurableSpace Ω)) 0) _ (hN𝓖 0).compl,
        fun i => (hN𝓖 i).compl.inter (hσ i)⟩)
  have hAT : ∀ ω ∈ A, (σ ω : ℝ≥0∞) < ζ₀ ω := fun ω hω =>
    (hA₀τ ω hω.1).1.trans_le (hNc ω hω.2).1
  have hρL : (Word.one .right x ρ).ρL = (Word.one .right 0 ρ).ρL :=
    (ρL_one_right_eq x ρ).trans (ρL_one_right_eq 0 ρ).symm
  have hρR : (Word.one .right x ρ).ρR = (Word.one .right 0 ρ).ρR :=
    (ρR_one_right_eq x ρ).trans (ρR_one_right_eq 0 ρ).symm
  rw [hρL, hρR] at hG
  have hword : ∀ᵐ ω ∂Q, ω ∈ A →
      wordAt W₀ VL₀ VR₀ σ ω = ((Word.one .right 0 ρ).xL, (Word.one .right 0 ρ).xR) := by
    refine Eventually.of_forall fun ω hω => ?_
    obtain ⟨hστ, hc⟩ := hA₀τ ω hω.1
    obtain ⟨-, hag'⟩ := hNc ω hω.2
    refine Prod.ext (funext fun i => absurd i.2 (Nat.not_lt_zero _)) (funext fun j => ?_)
    have hj : j = ⟨0, h0⟩ := Fin.ext (by
      have := j.2; change j.1 < 1 at this; show j.1 = 0; omega)
    subst hj
    rw [xR_one_right_eq]
    show VR₀ ⟨0, h0⟩ (σ ω) ω - W₀ (σ ω) ω = 0
    rw [← (hag' _ hστ).2.2, ← (hag' _ hστ).1, hc, sub_self]
  have hres := ae_flowScreen_restart hq hρ hρa hG hσ hA hAT hword
  filter_upwards [hres, measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω hωN hωA g hg L hL hgW
  obtain ⟨hτζ, hag'⟩ := hNc ω hωN
  have hστ := (hA₀τ ω hωA).1
  refine hω ⟨hωA, hωN⟩ g hg L (hL.trans (tsub_le_tsub_right hτζ _)) fun t ht => ?_
  have hst : ((σ ω + t : ℝ≥0) : ℝ≥0∞) < τ ω :=
    Sec2.Assembly2.coe_lt_sub_iff.1 (ht.trans_le hL)
  rw [← (hag' _ hst).1, ← (hag' _ hστ).1]
  exact hgW t ht

/-- The flow screen up to `life` depends only on the driver before `life`. -/
theorem flowScreen_congr {W W' : ℝ≥0 → ℝ} {life : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < life → W t = W' t) (hW : FlowScreen W life) :
    FlowScreen W' life := by
  intro v hv hvl
  obtain ⟨ε, hε, hs⟩ := hW v hv hvl
  refine ⟨ε, hε, fun ζ hζ hζε ⟨U, hU⟩ => hs ζ hζ hζε ⟨U, hU.1, fun t ht => ⟨(hU.2 t ht).1, ?_⟩⟩⟩
  have hlt : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1]; exact ht.2)) hvl
  have h2 := (hU.2 t ht).2
  beta_reduce at h2 ⊢
  rw [h2, h _ hlt]

/-! ### The contact in the window -/

namespace WinHyp

open IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto IGBlueprint.Lib.ChartInst

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0} {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}

/-- The window clock read at a random real time. -/
def winClk (q ρ : ℝ) (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g βt : ℝ≥0 → Ω → ℝ) (G : Set Ω)
    (s : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (clkW q ρ p cap a0 w g βt G ω (s ω)).toNNReal

theorem winClk_le_iff (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G) {s : Ω → ℝ≥0}
    (v : ℝ≥0) (ω : Ω) :
    winClk q ρ p cap a0 w g βt G s ω ≤ v ↔ s ω ≤ tauW q ρ p cap a0 w g βt G v ω := by
  constructor
  · intro hle
    have h1 : clkW q ρ p cap a0 w g βt G ω (s ω) ≤ v := Real.toNNReal_le_iff_le_coe.1 hle
    rw [← h.clkW_tauW v ω] at h1
    exact (h.clkW_strictMono ω).le_iff_le.1 h1
  · intro hle
    refine Real.toNNReal_le_iff_le_coe.2 ?_
    rw [← h.clkW_tauW v ω]
    exact (h.clkW_strictMono ω).monotone hle

/-- **The clock of a stopping time is a stopping time of the time-changed filtration.** -/
theorem isStoppingTime_winClk (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
    {s : Ω → ℝ≥0} (hs : IsStoppingTime 𝓗 fun ω => (s ω : WithTop ℝ≥0)) :
    IsStoppingTime (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      fun ω => (winClk q ρ p cap a0 w g βt G s ω : WithTop ℝ≥0) := by
  intro v
  rw [Zhan.Retarget.timeChangeFilt_apply]
  have e : {ω | (winClk q ρ p cap a0 w g βt G s ω : WithTop ℝ≥0) ≤ (v : WithTop ℝ≥0)} =
      {ω | (s ω : WithTop ℝ≥0) ≤ ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω} := by
    ext ω
    simp only [mem_ofPred_eq, h.invClock_eq, WithTop.coe_le_coe]
    exact winClk_le_iff h v ω
  rw [e]
  exact IsStoppingTime.measurableSet_stopping_time_le hs (h.isStoppingTime_invClk v)

/-- The events known at a stopping time are known at its clock. -/
theorem measurableSet_winClk (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
    {s : Ω → ℝ≥0} (hs : IsStoppingTime 𝓗 fun ω => (s ω : WithTop ℝ≥0)) {A : Set Ω}
    (hA : MeasurableSet[hs.measurableSpace] A) :
    MeasurableSet[(isStoppingTime_winClk h hs).measurableSpace] A := by
  have hpiece : ∀ v : ℝ≥0,
      MeasurableSet[Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v]
        (A ∩ {ω | (winClk q ρ p cap a0 w g βt G s ω : WithTop ℝ≥0) ≤ (v : WithTop ℝ≥0)}) :=
      fun v => by
    rw [Zhan.Retarget.timeChangeFilt_apply]
    have e : A ∩ {ω | (winClk q ρ p cap a0 w g βt G s ω : WithTop ℝ≥0) ≤ (v : WithTop ℝ≥0)} =
        A ∩ {ω | (s ω : WithTop ℝ≥0) ≤ ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, h.invClock_eq, WithTop.coe_le_coe,
        winClk_le_iff h v ω]
    rw [e]
    exact (hs.min (h.isStoppingTime_invClk v)).measurableSpace_mono (h.isStoppingTime_invClk v)
      (fun ω => min_le_right _ _) _
      (IsStoppingTime.measurableSet_inter_le hs (h.isStoppingTime_invClk v) A hA)
  refine ((isStoppingTime_winClk h hs).measurableSet A).2 ⟨?_, hpiece⟩
  have e : A = ⋃ n : ℕ,
      A ∩ {ω | (winClk q ρ p cap a0 w g βt G s ω : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_ge (winClk q ρ p cap a0 w g βt G s ω)
      exact ⟨n, hω, WithTop.coe_le_coe.2 hn⟩
    · rintro ⟨n, hω, -⟩
      exact hω
  rw [e]
  exact MeasurableSet.iUnion fun n => le_iSup (fun v =>
    (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono v :
      MeasurableSpace Ω)) (n : ℝ≥0) _ (hpiece n)

/-- **The flow screen at the first contact in the window, right word.** Almost surely, at the
clock `u(r)` of a first zero `r` of the gap before the exit, every continuous driver agreeing with
the window driver restarted at `u(r)` before some `L ≤ τE - u(r)` has the flow screen up to `L`
(`ae_screen_of_stop` at the clock of the first zero, a stopping time). -/
theorem ae_screen_right (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
    [IsProbabilityMeasure P] (hq4 : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q)
    (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr) :
    ∀ᵐ ω ∂P, ω ∈ G → ∀ r : ℝ, 0 ≤ r → r < S2 p w G cap ω → Real.sin (rp g ω r / 2) = 0 →
      (∀ r' ∈ Ico 0 r, Real.sin (rp g ω r' / 2) ≠ 0) →
      ∀ g' : ℝ≥0 → ℝ, Continuous g' → ∀ L : ℝ≥0∞,
      L ≤ τE p cap a0 w G ω - (((up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal : ℝ≥0) : ℝ≥0∞) →
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < L →
        WE q ρ p cap a0 w g βt G ((up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal + t) ω -
          WE q ρ p cap a0 w g βt G (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal ω = g' t) →
      FlowScreen g' L := by
  have hE := h.isSLEEvolutionUpTo_right hρ hPG hgap hpos hx
  have hE' : Sec2.IsSLEEvolutionUpTo q (Word.one .right xr ρ).xL (Word.one .right xr ρ).xR
      (Word.one .right xr ρ).ρL (Word.one .right xr ρ).ρR P
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (WE q ρ p cap a0 w g βt G) ![] (fun _ => VE q ρ p cap a0 w g βt G)
      (BE q ρ p cap a0 w g βt G) (τE p cap a0 w G) := by
    rw [xL_one_right_eq, xR_one_right_eq, ρL_one_right_eq, ρR_one_right_eq]
    exact hE
  have hgood0 : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord (![] : Fin 0 → ℝ) ![ρ]
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) ![]
        (fun _ => VE q ρ p cap a0 w g βt G) (T3 p cap a0 w G) ω) := by
    filter_upwards [hPG] with ω hω
    have hcp := h.clockPath (βt := βt) hω (hgap ω hω) (hpos ω hω).ne'
    have hd := hcp.Wh_le_Vh (hpos ω hω) (h.S3_mem hcap hy4 hω)
    have hd' := h.VE_sub_WE_T3 hcap hy4 hω
    refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
      fun a b _ => by rw [Subsingleton.elim a b], fun i => ?_⟩, not_threshold_one hρ _ _ _⟩
    simp only [Sec2.Assembly2.contWord]
    rw [hd']
    linarith
  have hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord (Word.one .right xr ρ).ρL
      (Word.one .right xr ρ).ρR
      (Sec2.Assembly2.contWord (WE q ρ p cap a0 w g βt G) ![]
        (fun _ => VE q ρ p cap a0 w g βt G) (T3 p cap a0 w G) ω) := by
    rw [ρL_one_right_eq, ρR_one_right_eq]
    exact hgood0
  have hTτ : ∀ᵐ ω ∂P, (T3 p cap a0 w G ω : ℝ≥0∞) < τE p cap a0 w G ω := by
    filter_upwards [hPG] with ω hω using h.T3_lt_τE hcap hy4 hω
  have h0 : 0 < (Word.one .right xr ρ).right.length := Nat.one_pos
  -- the first zero of the gap before `K`, a stopping time
  set U : ℝ≥0 → Ω → ℝ := fun t ω => Real.sin (g t ω / 2) with hU
  have hUa : Adapted 𝓗 U := fun t =>
    Real.continuous_sin.measurable.comp ((h.hgm t).measurable.div_const 2)
  have hUc : ∀ ω, Continuous (U · ω) := fun ω =>
    Real.continuous_sin.comp ((h.hgc ω).div_const 2)
  set ρK : ℕ → Ω → ℝ≥0 := fun K => hittingBtwn U {0} 0 (K : ℝ≥0) with hρK
  have hρs : ∀ K : ℕ, IsStoppingTime 𝓗 fun ω => (ρK K ω : WithTop ℝ≥0) := fun K =>
    Semimart.isStoppingTime_exit hUa hUc isClosed_singleton _
  have h𝓘 := Ito.le_usualAugmentation
    (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono) P
  have hK : ∀ K : ℕ, ∀ᵐ ω ∂P, ω ∈ G ∩ {ω | ((K : ℝ≥0) : WithTop ℝ≥0) ≤ ρK K ω}ᶜ ∩
      {ω | (S2 p w G cap ω : WithTop ℝ≥0) ≤ ρK K ω}ᶜ →
      ∀ g' : ℝ≥0 → ℝ, Continuous g' → ∀ L : ℝ≥0∞,
      L ≤ τE p cap a0 w G ω - winClk q ρ p cap a0 w g βt G (ρK K) ω →
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < L →
        WE q ρ p cap a0 w g βt G (winClk q ρ p cap a0 w g βt G (ρK K) ω + t) ω -
          WE q ρ p cap a0 w g βt G (winClk q ρ p cap a0 w g βt G (ρK K) ω) ω = g' t) →
      FlowScreen g' L := fun K => by
    have hσ := isStoppingTime_winClk h (hρs K)
    have hσa : IsStoppingTime (usualAugmentation
        (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono) P)
        fun ω => (winClk q ρ p cap a0 w g βt G (ρK K) ω : WithTop ℝ≥0) :=
      fun u => h𝓘 u _ (hσ u)
    have hGρ : MeasurableSet[(hρs K).measurableSpace] G :=
      ((hρs K).measurableSet G).2 ⟨le_iSup (fun t => (𝓗 t : MeasurableSpace Ω)) 0 _ h.hG,
        fun i => (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ i) _ h.hG).inter (hρs K i)⟩
    have hAρ : MeasurableSet[(hρs K).measurableSpace]
        (G ∩ {ω | ((K : ℝ≥0) : WithTop ℝ≥0) ≤ ρK K ω}ᶜ ∩
          {ω | (S2 p w G cap ω : WithTop ℝ≥0) ≤ ρK K ω}ᶜ) :=
      (hGρ.inter (IsStoppingTime.measurableSet_stopping_time_le
        (isStoppingTime_const 𝓗 (K : ℝ≥0)) (hρs K)).compl).inter
        (IsStoppingTime.measurableSet_stopping_time_le h.isStoppingTime_S2 (hρs K)).compl
    have hA := Ito.measurableSpace_le_of_filtration_le h𝓘 hσ hσa _
      (measurableSet_winClk h (hρs K) hAρ)
    refine ae_screen_of_stop hq4 hρ hρa hE' (h.isStoppingTime_T3_aug hcap hy4)
      (h.T3_pos hcap hy4) hTτ hgood h0 hσa hA fun ω hω => ?_
    obtain ⟨⟨hωG, hρK⟩, hρS⟩ := hω
    simp only [mem_compl_iff, mem_ofPred_eq, not_le, WithTop.coe_lt_coe] at hρK hρS
    have hex : hittingBtwn U {0} 0 (K : ℝ≥0) ω < (K : ℝ≥0) := hρK
    obtain ⟨j, hj, hjU⟩ := (hittingBtwn_lt_iff (u := U) (s := {0}) (n := 0) (ω := ω)
      (K : ℝ≥0) le_rfl).1 hex
    have hmem := QuantumZipper.Williams.mem_hittingBtwn_of_isClosed hUc isClosed_singleton
      (m := (K : ℝ≥0)) (ω := ω) ⟨j, Ico_subset_Icc_self hj, hjU⟩
    have hz : Real.sin (rp g ω (ρK K ω : ℝ) / 2) = 0 := by
      simp only [rp, Real.toNNReal_coe]
      exact hmem
    have hne : ∀ r' ∈ Ico 0 (ρK K ω : ℝ), Real.sin (rp g ω r' / 2) ≠ 0 := fun r' hr' => by
      simp only [rp]
      have hlt : r'.toNNReal < ρK K ω := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr'.1]; exact hr'.2
      exact notMem_of_lt_hittingBtwn hlt zero_le
    obtain ⟨h1, h2, -⟩ := contact_of_gap_zero h hωG (hgap ω hωG) (hpos ω hωG).ne'
      (NNReal.coe_nonneg _) (NNReal.coe_lt_coe.2 hρS) hz hne
    have hcl : winClk q ρ p cap a0 w g βt G (ρK K) ω =
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) (ρK K ω)).toNNReal := by
      rw [winClk, h.clkW_of_mem hωG, min_eq_left hρS.le, sub_self, add_zero]
      rfl
    rw [hcl]
    exact ⟨h1, h2⟩
  filter_upwards [ae_all_iff.2 hK] with ω hall hωG r hr0 hrS hz hne g' hg' L hL hgW
  obtain ⟨K, hKr⟩ := exists_nat_gt r
  have hρr : ρK K ω = r.toNNReal := by
    refine le_antisymm (hittingBtwn_le_of_mem zero_le ?_ ?_) ?_
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hKr.le
    · show Real.sin (g r.toNNReal ω / 2) ∈ ({0} : Set ℝ)
      exact hz
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨j, hj, hjU⟩ := (hittingBtwn_lt_iff (u := U) (s := {0}) (n := 0) (ω := ω)
        r.toNNReal (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hKr.le)).1 hlt
      have hj' : (j : ℝ) ∈ Ico 0 r := ⟨j.coe_nonneg, by
        have := hj.2; rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0] at this; exact this⟩
      exact hne j hj' (by simpa [rp] using hjU)
  have hrS' : r.toNNReal < S2 p w G cap ω := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]; exact hrS
  have hcl : winClk q ρ p cap a0 w g βt G (ρK K) ω =
      (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r).toNNReal := by
    rw [winClk, hρr, h.clkW_of_mem hωG, min_eq_left hrS'.le, sub_self, add_zero]
    show (up (a0 ω) p.ε (y0 p w ω) (rp w ω) (r.toNNReal : ℝ)).toNNReal = _
    rw [Real.coe_toNNReal _ hr0]
  have hA : ω ∈ G ∩ {ω | ((K : ℝ≥0) : WithTop ℝ≥0) ≤ ρK K ω}ᶜ ∩
      {ω | (S2 p w G cap ω : WithTop ℝ≥0) ≤ ρK K ω}ᶜ := by
    refine ⟨⟨hωG, ?_⟩, ?_⟩ <;> simp only [mem_compl_iff, mem_ofPred_eq, not_le,
      WithTop.coe_lt_coe, hρr]
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]; exact_mod_cast hKr
    · exact hrS'
  rw [← hcl] at hL hgW
  exact hall K hA g' hg' L hL hgW

theorem continuous_winDrv (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G) (ω : Ω) :
    Continuous fun v => WE q ρ p cap a0 w g βt G v ω :=
  (((continuous_At h.hwc h.hε h.hεπ ω).mul (continuous_Zt h.hwc h.hε h.hεπ ω)).add
    (continuous_Ct h.hwc h.hε h.hεπ ω)).comp (h.continuous_tauW ω)

/-- The canonical window driver in chart time is the window evolution's driver. -/
theorem chD_eq_WE (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G) {ω : Ω}
    (hω : ω ∈ G) {T0 : ℝ} (hT0 : 0 ≤ T0) (hTS : T0 < S2 p w G cap ω) {v : ℝ}
    (hv : v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) :
    chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 v = WE q ρ p cap a0 w g βt G v.toNNReal ω := by
  have hw := continuous_rp h.hwc ω
  have hεπ : p.ε < π := by linarith [h.hε4, h.hε]
  have hA0 := h.a0_pos hω
  have hmono := up_strictMonoOn (y0 := y0 p w ω) hw h.hε hεπ hA0
  have hcU : ContinuousOn (up (a0 ω) p.ε (y0 p w ω) (rp w ω)) (Icc 0 T0) := fun x hx =>
    (hasDerivWithinAt_up hw h.hε hεπ hT0 hx).continuousWithinAt
  obtain ⟨hi1, hi2⟩ := IGBlueprint.Lib.SW.invClock_spec hT0 hcU
    (up_zero (A0 := a0 ω) (ε := p.ε) (y0 := y0 p w ω) (w := rp w ω)) hv
  have hS0 : (0 : ℝ) ≤ S2 p w G cap ω := NNReal.coe_nonneg _
  have huTS : up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 <
      up (a0 ω) p.ε (y0 p w ω) (rp w ω) (S2 p w G cap ω) :=
    hmono (mem_Ici.2 hT0) (mem_Ici.2 hS0) hTS
  have hvS : ((v.toNNReal : ℝ≥0) : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω := by
    rw [Real.coe_toNNReal _ hv.1]; exact hv.2.trans huTS.le
  have hτu := h.ut_tauW hω hvS
  rw [Real.coe_toNNReal _ hv.1] at hτu
  have heq : (tauW q ρ p cap a0 w g βt G v.toNNReal ω : ℝ) =
      IGBlueprint.Lib.SW.invClock (up (a0 ω) p.ε (y0 p w ω) (rp w ω)) T0 v :=
    hmono.injOn (mem_Ici.2 (NNReal.coe_nonneg _)) (mem_Ici.2 hi1.1) (hτu.trans hi2.symm)
  rw [chD, max_eq_right (le_min hT0 hi1.1), min_eq_right hi1.2, ← heq]
  rfl

/-- **The flow screens of the canonical window traces**, for one path: in every window `T₀ < cap`
with pole clearance `4ε`, the chordal driver restarted at the chart time `u(r)` of a first zero
`r < T₀` of the gap has the flow screen up to `u(T₀)`. -/
def ScreenW (p : Prm) (cap : ℝ≥0) (a0 : Ω → ℝ) (w g : ℝ≥0 → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ T0 : ℝ, 0 ≤ T0 → T0 < cap →
    (∀ r ∈ Icc 0 T0, Yp p.ε (y0 p w ω) (rp w ω) r ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε)) →
    ∀ r ∈ Ico 0 T0, Real.sin (rp g ω r / 2) = 0 →
      (∀ r' ∈ Ico 0 r, Real.sin (rp g ω r' / 2) ≠ 0) →
      FlowScreen (fun v : ℝ≥0 =>
          chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r + v) -
            chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) r))
        (ENNReal.ofReal (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 -
          up (a0 ω) p.ε (y0 p w ω) (rp w ω) r))

/-- **Flow screens in the window, real chart time, right word.** -/
theorem ae_screenW_right (h : ChartInst.WinHyp 𝓗 P q μ ρ p cap a0 w g β βt m G)
    [IsProbabilityMeasure P] (hq4 : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q)
    (hPG : ∀ᵐ ω ∂P, ω ∈ G)
    (hcap : 0 < cap) (hy4 : ∀ ω ∈ G, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε))
    (hgap : ∀ ω ∈ G, GapOn (rp w ω) (rp g ω) (S2 p w G cap ω))
    (hpos : ∀ ω ∈ G, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0)) {xr : ℝ}
    (hx : ∀ ω ∈ G, Vh (a0 ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xr) :
    ∀ᵐ ω ∂P, ω ∈ G → ScreenW p cap a0 w g ω := by
  filter_upwards [ae_screen_right h hq4 hρ hρa hPG hcap hy4 hgap hpos hx]
    with ω hs hG T0 hT0 hTc hin r hr hz hne
  have hw := continuous_rp h.hwc ω
  have hεπ : p.ε < π := by linarith [h.hε4, h.hε]
  have hA0 := h.a0_pos hG
  have hmono := up_strictMonoOn (y0 := y0 p w ω) hw h.hε hεπ hA0
  have hTS := h.lt_S2_of_inside hG hT0 hTc hin
  have hS0 : (0 : ℝ) ≤ S2 p w G cap ω := NNReal.coe_nonneg _
  set u := up (a0 ω) p.ε (y0 p w ω) (rp w ω) with hudef
  have hur0 : 0 ≤ u r := up_nonneg hw h.hε hεπ hA0 hr.1
  have hurT : u r ≤ u T0 := (hmono.le_iff_le (mem_Ici.2 hr.1) (mem_Ici.2 hT0)).2 hr.2.le
  have huTS : u T0 < u (S2 p w G cap ω) := hmono (mem_Ici.2 hT0) (mem_Ici.2 hS0) hTS
  set c : ℝ≥0 := (u r).toNNReal with hcdef
  have hc : (c : ℝ) = u r := Real.coe_toNNReal _ hur0
  set L := ENNReal.ofReal (u T0 - u r) with hLdef
  have hL : L ≤ τE p cap a0 w G ω - ((c : ℝ≥0) : ℝ≥0∞) := by
    rw [h.ae_mem_lt hG]
    have e : ((c : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (u r) := rfl
    rw [e, ← ENNReal.ofReal_sub _ hur0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfs := hs hG r hr.1 (hr.2.trans hTS) hz hne
    (fun v : ℝ≥0 => WE q ρ p cap a0 w g βt G (c + v) ω - WE q ρ p cap a0 w g βt G c ω)
    (((continuous_winDrv h ω).comp (continuous_const.add continuous_id)).sub continuous_const)
    L hL (fun _ _ => rfl)
  refine flowScreen_congr (fun t ht => ?_) hfs
  have ht' : (t : ℝ) < u T0 - u r := by
    rw [hLdef, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top] at ht
    simpa using ht
  have h1 := chD_eq_WE h hG hT0 hTS (v := u r + t) ⟨by positivity, by linarith⟩
  have h2 := chD_eq_WE h hG hT0 hTS (v := u r) ⟨hur0, hurT⟩
  have e : (u r + t).toNNReal = c + t := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity), NNReal.coe_add, hc]
  rw [h1, h2, e]

end WinHyp

open IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartIto IGBlueprint.Lib.ChartInst in
/-- **Flow screens in the windows of one right word, under the original measure** (Girsanov
removes the pole drift, conditioning on the time-0 event fixes the word, as in
`ae_landW_event`). -/
theorem ae_screenW_event {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
    {w g β : ℝ≥0 → Ω → ℝ} {Gd : Set Ω} (hq4 : 4 < q) (hε : 0 < p.ε) (hε4 : 4 * p.ε ≤ π)
    (hρ : -2 < ρ) (hρa : ρ < avoid q) (hcap : 0 < cap) (hwm : StronglyAdapted 𝓗 w)
    (hwc : ∀ ω, Continuous (w · ω)) (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (hβ : IsFilteredBrownianReal 𝓗 β P) (hβc : ∀ ω, Continuous (β · ω)) (hβ0 : ∀ ω, β 0 ω = 0)
    (hGd : MeasurableSet[𝓗 0] Gd)
    (hpath : ∀ ω ∈ Gd, GoodPath q μ ρ (rp w ω) (rp g ω) (rp β ω))
    (hgap : ∀ ω ∈ Gd, ∀ T : ℝ, 0 ≤ T → GapOn (rp w ω) (rp g ω) T)
    (m : ℕ) (side : Bool) {xv : ℝ} (hxv : 0 < xv)
    (hside : ∀ ω ∈ EvW p w g Gd m side xv, 0 < Real.sin ((y0 p w ω - g 0 ω) / 2)) :
    ∀ᵐ ω ∂P, ω ∈ EvW p w g Gd m side xv → WinHyp.ScreenW p cap (a0F p w g) w g ω := by
  have hq : 0 < q := by linarith
  have hεπ : p.ε < π := by linarith
  set E := EvW p w g Gd m side xv with hEdef
  have hE0 : MeasurableSet[𝓗 0] E := measurableSet_EvW hε hεπ hwm hgm hGd m side xv
  have hEm : MeasurableSet E := 𝓗.le 0 _ hE0
  obtain ⟨Q, hQ, βt, hβt, hβtc, hgir⟩ := ChartGirs.exists_girsanov hβ hβc
    (Y := Yt p w) (measurable_Yt hwm hwc hε hεπ) (continuous_Yt hwc hε hεπ)
    (continuous_thG (q := q) (μ := μ) (ρ := ρ) hε hεπ) (abs_thG_le hq hε hεπ) cap
  have : IsProbabilityMeasure Q := hQ.isProb
  by_cases hQE : Q E = 0
  · have hPE : P E = 0 := hQ.ac' hQE
    have : ∀ᵐ ω ∂P, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 hPE
    filter_upwards [this] with ω hω h using absurd h hω
  refine hQ.ac'.ae_le (ae_of_cond hEm ?_)
  have : IsProbabilityMeasure (Q[|E]) := cond_isProbabilityMeasure hQE
  have hBc := AuditFix.Markov.isFilteredBrownianReal_cond hβt hE0 hQE
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hW : ChartInst.WinHyp 𝓗 (Q[|E]) q μ ρ p cap (a0F p w g) w g β βt ((m : ℝ) + 1) E :=
    { hq := hq, hε := hε, hε4 := hε4, hm := hm, hwm := hwm, hwc := hwc, hgm := hgm, hgc := hgc,
      ha := measurable_a0F hwm hgm, hB := hBc, hBc := hβtc
      hB0 := fun ω => by
        have := hgir ω 0 zero_le
        rw [this, hβ0]; simp
      hG := hE0
      good := fun ω hω =>
        { path := hpath ω hω.1
          gir := fun t ht => hgir ω t ht
          y0mem := by
            have := hω.2.1
            exact ⟨by linarith [this.1, hε], by linarith [this.2, hε]⟩
          a0mem := hω.2.2.1 } }
  have hPG : ∀ᵐ ω ∂Q[|E], ω ∈ E := ae_cond_mem hEm
  have hy4 : ∀ ω ∈ E, y0 p w ω ∈ Icc (4 * p.ε) (2 * π - 4 * p.ε) := fun ω hω => hω.2.1
  have hgap' : ∀ ω ∈ E, GapOn (rp w ω) (rp g ω) (S2 p w E cap ω) := fun ω hω =>
    hgap ω hω.1 _ (NNReal.coe_nonneg _)
  have hx : ∀ ω ∈ E, Vh (a0F p w g ω) p.ε (y0 p w ω) (rp w ω) (rp g ω) 0 = xv := fun ω hω => by
    rw [Vh_zero_eq hwc hε hεπ]; exact hω.2.2.2.2
  have hpos : ∀ ω ∈ E, 0 < Real.sin (bb p.ε (y0 p w ω) (rp w ω) (rp g ω) 0) := fun ω hω => by
    rw [bb_zero hwc hε hεπ]; exact hside ω hω
  exact WinHyp.ae_screenW_right hW hq4 hρ hρa hPG hcap hy4 hgap' hpos hx

end IGBlueprint.Lib.N20_2
