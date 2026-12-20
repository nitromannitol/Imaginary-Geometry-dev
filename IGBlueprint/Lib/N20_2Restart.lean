import IGBlueprint.Lib.N20_2Hist
import InteractingSLE.Spec.Sec7.ContinuityProb3Random
import InteractingSLE.Spec.Sec7.ContinuityProb4Restart

/-!
# Node 20.2: the flow screen after a restart at a stopping time

The screen event of `N20_2Hist` is coded on solution codes (`screenCode`). Its canonical law at
the word with one mark of weight `ρ` at `0⁺` is one by the early visits on a seeded run. By the
code-form restart at a stopping time (`Sec7.Band.ae_restart_mem_of_codeLaw`, the strong Markov
property of the integrated evolution), every integrated evolution whose word at a stopping time
`T` is that word has, almost surely, the flow screen for the driver restarted at `T`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.LawUnique
open InteractingSLE.Sec2.Assembly InteractingSLE.Sec7.RandRestart

/-- The killed history of a driver path with a lifetime (the marks read as `0`). -/
def pathHist (w : Word) (p : (ℝ≥0 → ℝ) × ℝ≥0∞) : HistorySpace w.left.length w.right.length :=
  killedHistory (fun t (p : (ℝ≥0 → ℝ) × ℝ≥0∞) => p.1 t) (fun _ _ _ => (0 : ℝ))
    (fun _ _ _ => (0 : ℝ)) (fun p => p.2) p

theorem measurable_pathHist (w : Word) : Measurable (pathHist w) := by
  refine measurable_killedHistory fun r A hA => ?_
  have hm : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0∞ =>
      (p.1 r, (fun _ : Fin w.left.length => (0 : ℝ)), fun _ : Fin w.right.length => (0 : ℝ)) :=
    ((measurable_pi_apply r).comp measurable_fst).prodMk measurable_const
  exact (measurableSet_lt measurable_const measurable_snd).inter (hm hA)

/-- The solution codes whose driver has the screen event up to the lifetime. -/
def screenCode (w : Word) : Set (XCode w.left.length w.right.length) :=
  (fun x => (cw x, cζ x)) ⁻¹' (pathHist w ⁻¹' ScreenSet w)

theorem measurableSet_screenCode (w : Word) : MeasurableSet (screenCode w) :=
  measurable_cw_cζ ((measurable_pathHist w) measurableSet_screenSet)

theorem pathHist_congr (w : Word) {g g' : ℝ≥0 → ℝ} {τ : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ → g t = g' t) : pathHist w (g, τ) = pathHist w (g', τ) := by
  simp only [pathHist, killedHistory]
  refine Prod.ext rfl (funext fun p => ?_)
  by_cases hp : (dyadicTime p : ℝ≥0∞) < τ
  · simp only [if_pos hp, h _ hp]
  · simp only [if_neg hp]

/-- The canonical law of the screen event is one at the word with one mark of weight `ρ` at `0⁺`. -/
theorem codeLaw_screenCode_compl {q ρ : ℝ} (hq : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q) :
    codeLaw q (Word.one .right 0 ρ).ρL (Word.one .right 0 ρ).ρR
      (screenCode (Word.one .right 0 ρ))ᶜ
      ((Word.one .right 0 ρ).xL, (Word.one .right 0 ρ).xR) = 0 := by
  have hq0 : 0 < q := by linarith
  let w := Word.one .right 0 ρ
  let w' := N6_3.seeded w
  have hwo : w'.ordered := N6_3.ordered_more (ready_one_right_zero hρ).1
  have hμ : IsStageLaw q w' (stageLaw q w') :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hq0 hwo)
  obtain ⟨e, X, hR, -⟩ := hμ
  have hfs := ae_seeded_flowScreen hq hρ hρa hR
  obtain ⟨-, ⟨F, B, hP, hE⟩, hae⟩ := hR
  haveI := hP
  have noLeft : ∀ i, i ∉ range (Fin.succOrderEmb w.left.length) → w'.ρL i = 0 := by
    rintro ⟨i, hi⟩ h
    cases i with
    | zero => rfl
    | succ i => exact (h ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, rfl⟩).elim
  have noRight : ∀ i, i ∉ range (Fin.succOrderEmb w.right.length) → w'.ρR i = 0 := by
    rintro ⟨i, hi⟩ h
    cases i with
    | zero => rfl
    | succ i => exact (h ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, rfl⟩).elim
  have hE' := N1_1.evo_congr (xL' := w.xL) (xR' := w.xR) (ρL' := w.ρL) (ρR' := w.ρR)
    rfl rfl rfl rfl
    (hE.compEmb (Fin.succOrderEmb w.left.length) (Fin.succOrderEmb w.right.length) noLeft noRight)
  have hsep : ∀ i j, (Word.one .right 0 ρ).xL i < (Word.one .right 0 ρ).xR j :=
    fun i _ => absurd i.2 (Nat.not_lt_zero _)
  have key := measure_eventOf_eq_codeLaw hq0 hsep hE'
    (Φ := fun g τ => pathHist (Word.one .right 0 ρ) (g, τ) ∉ ScreenSet (Word.one .right 0 ρ))
    (measurableSet_screenCode _).compl (fun _ _ _ => Iff.rfl)
    (fun g g' τ h hn => by rwa [← pathHist_congr _ h])
  rw [← key]
  refine ae_iff.1 ?_
  filter_upwards [hfs, hae, hE.2.2.2.2] with ω hscr hω hp
  exact mem_screenSet_of_flowScreen (W := fun t (p : (ℝ≥0 → ℝ) × ℝ≥0∞) => p.1 t)
    (V := fun p => p.2) (ω := ((fun t => (X ω).W t), (X ω).life)) hω.1.1 hp.1
    (fun _ _ => rfl) hscr

/-- The stage driver read from a killed history is the path's driver before the lifetime, for a
path continuous before the lifetime, from `0`, with a left limit at a finite lifetime. -/
theorem stageOfHist_W_eq_on {w : Word} {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {V : Ω → ℝ≥0∞} {ω : Ω} {f : ℝ≥0 → ℝ} (hf : ContinuousOn f {t | (t : ℝ≥0∞) < V ω})
    (hf0 : f 0 = 0)
    (hlim : ∀ x : ℝ≥0, 0 < x → (x : ℝ≥0∞) = V ω → ∃ L, Tendsto f (𝓝[<] x) (𝓝 L))
    (hWf : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → W t ω = f t) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < V ω) :
    (N2_3.stageOfHist w (killedHistory W VL VR V ω)).W t = f t := by
  set γ := killedHistory W VL VR V ω with hγ
  set h := N2_3.histCoord (fun v : DrivingValue w.left.length w.right.length => v.1) γ with hh
  have hopen : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < V ω} :=
    isOpen_lt ENNReal.continuous_coe continuous_const
  have hhf : ∀ t : ℝ≥0, (t : ℝ≥0∞) < V ω → h t = f t := fun t ht => by
    refine N2_3.histCoord_eq ((hf t ht).continuousAt (hopen.mem_nhds ht)) fun n => ?_
    have hd : ((dyadicTime (lowerDyadic t n) : ℝ≥0) : ℝ≥0∞) < V ω :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (dyadicTime_lowerDyadic_le t n)) ht
    simp only [hγ, killedHistory]
    rw [if_pos hd]
    exact hWf _ hd
  have hspec := StageLaw.frzVal_spec (x₀ := 0) (T := V ω) (f := h)
    (hf.congr fun t ht => hhf t ht) (fun hV => by rw [hhf 0 (by simpa using hV), hf0])
    (fun x hx hxV => by
      obtain ⟨L, hL⟩ := hlim x hx hxV
      refine ⟨L, hL.congr' (eventually_nhdsWithin_of_forall fun s hs => (hhf s ?_).symm)⟩
      rw [← hxV]
      exact ENNReal.coe_lt_coe.2 hs)
  show StageLaw.frzPath 0 (V ω) h t = f t
  rw [StageLaw.frzPath_eq hspec.1, hspec.2.2.1 t ht, hhf t ht]

theorem hullScreen_mono {W : ℝ≥0 → ℝ} {life L : ℝ≥0∞} (h : HullScreen W life) (hL : L ≤ life) :
    HullScreen W L := fun q hq hqL => h q hq (hqL.trans_le hL)

/-- **The flow screen after a restart at a stopping time.** Let an integrated evolution with
parameter `q > 4` and the weights of the word with one mark of weight `ρ ∈ (-2, q/2 - 2)` at `0⁺`
reach that word (seen from the driver) at a stopping time `T`, on an event `A ∈ 𝓕_T` where
`T < ζ`. Then almost surely on `A`, every continuous driver agreeing with the restarted driver
`W_{T+·} - W_T` before some `L ≤ ζ - T` has the flow screen up to `L`. -/
theorem ae_flowScreen_restart {q ρ : ℝ} (hq : 4 < q) (hρ : -2 < ρ) (hρa : ρ < avoid q)
    {xL : Fin (Word.one .right 0 ρ).left.length → ℝ}
    {xR : Fin (Word.one .right 0 ρ).right.length → ℝ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin (Word.one .right 0 ρ).left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin (Word.one .right 0 ρ).right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution q xL xR (Word.one .right 0 ρ).ρL (Word.one .right 0 ρ).ρR
      P 𝓕 W VL VR B ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) {A : Set Ω}
    (hA : MeasurableSet[hT.measurableSpace] A) (hAT : ∀ ω ∈ A, (T ω : ℝ≥0∞) < ζ ω)
    (hword : ∀ᵐ ω ∂P, ω ∈ A →
      wordAt W VL VR T ω = ((Word.one .right 0 ρ).xL, (Word.one .right 0 ρ).xR)) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ g : ℝ≥0 → ℝ, Continuous g → ∀ L : ℝ≥0∞, L ≤ ζ ω - T ω →
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < L → W (T ω + t) ω - W (T ω) ω = g t) → FlowScreen g L := by
  have hq0 : 0 < q := by linarith
  have hsep : ∀ i j, xL i < xR j := fun i _ => absurd i.2 (Nat.not_lt_zero _)
  obtain ⟨c, hc⟩ := Sec7.Band.ae_restart_mem_of_codeLaw hq0 hE hT hA
    (fun ω hω => ⟨hAT ω hω, Or.inr hsep⟩) (measurableSet_screenCode _) (by
      filter_upwards [hword] with ω hw hωA
      rw [hw hωA]
      exact codeLaw_screenCode_compl hq hρ hρa)
  filter_upwards [hc] with ω hω hωA g hg L hL hgW
  obtain ⟨hcr, hcζ, hdec, hlim, hS⟩ := hω hωA
  have hp := hcr.1.2.2
  have hS' : killedHistory (fun t (p : (ℝ≥0 → ℝ) × ℝ≥0∞) => p.1 t)
      (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => (0 : ℝ)) (fun p => p.2) (cw (c ω), cζ (c ω)) ∈
      ScreenSet (Word.one .right 0 ρ) := hS
  have hb : ∀ t : ℝ≥0, (t : ℝ≥0∞) < cζ (c ω) →
      (N2_3.stageOfHist (Word.one .right 0 ρ) (killedHistory
        (fun t (p : (ℝ≥0 → ℝ) × ℝ≥0∞) => p.1 t) (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => (0 : ℝ))
        (fun p => p.2) (cw (c ω), cζ (c ω)))).W t = cw (c ω) t := fun t ht =>
    stageOfHist_W_eq_on (w := Word.one .right 0 ρ) (W := fun t (p : (ℝ≥0 → ℝ) × ℝ≥0∞) => p.1 t)
      (VL := fun _ _ _ => (0 : ℝ)) (VR := fun _ _ _ => (0 : ℝ)) (V := fun p => p.2)
      (ω := (cw (c ω), cζ (c ω))) hp.2.2.2.1 hp.1 (fun x hx hxV => by
        have hxV' : (x : ℝ≥0∞) = cζ (c ω) := hxV
        have h0 : 0 < cζ (c ω) := by rw [← hxV']; exact_mod_cast hx
        have ht : cζ (c ω) < ⊤ := by rw [← hxV']; exact ENNReal.coe_lt_top
        obtain ⟨w₀, hw₀⟩ := hlim h0 ht
        refine ⟨w₀, ?_⟩
        have e : (cζ (c ω)).toNNReal = x := by rw [← hxV']; rfl
        rwa [e] at hw₀) (fun _ _ => rfl) (t := t) ht
  refine flowScreen_of_hullScreen hg (hullScreen_congr (N2_3.continuous_stageOfPaths _).1.1 hg
    (fun t htL => ?_) (hullScreen_mono hS' (hL.trans_eq hcζ.symm)))
  have htc : (t : ℝ≥0∞) < cζ (c ω) := htL.trans_le (hL.trans_eq hcζ.symm)
  exact (hb t htc).trans ((hdec t (hcζ ▸ htc)).1.trans (hgW t htL))


/-- **The flow screen under an affine change of driver**: if `D = b + a g(·/a²)` on `[0, V]` and `g`
has the flow screen past `V/a²`, then no point of `H` near `b` has a forward solution of `D` up to
`V` (the Brownian scaling of the forward flow, `LoewnerAlgebra.isForwardSol_scale`). -/
theorem noSol_of_affine {g : ℝ≥0 → ℝ} {life : ℝ≥0∞} (hscr : FlowScreen g life) {D : ℝ → ℝ}
    {a b V : ℝ} (ha : 0 < a) (hV : 0 < V) (hVl : (((V / a ^ 2).toNNReal : ℝ≥0) : ℝ≥0∞) < life)
    (hD : ∀ v ∈ Icc (0 : ℝ) V, D v = b + a * g (v / a ^ 2).toNNReal) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ ζ : ℂ, 0 < ζ.im → ‖ζ - b‖ < ε' →
      ¬ ∃ U, QuantumZipper.IsForwardSol D ζ V U := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hVa : 0 < V / a ^ 2 := div_pos hV ha2
  obtain ⟨ε, hε, h⟩ := hscr (V / a ^ 2).toNNReal (Real.toNNReal_pos.2 hVa) hVl
  refine ⟨a * ε, mul_pos ha hε, fun ζ hζ hζb ⟨U, hU⟩ => ?_⟩
  set z : ℂ := (ζ - b) / a with hz
  have haz : (a : ℂ) * z = ζ - b := by
    rw [hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ha.ne')]
  have hU' : QuantumZipper.IsForwardSol (fun s => a * g (s / a ^ 2).toNNReal) ((a : ℂ) * z) V
      U := by
    refine ⟨hU.1, fun t ht => ⟨(hU.2 t ht).1, ?_⟩⟩
    rw [(hU.2 t ht).2, hD t ht, haz]
    push_cast
    ring
  have hs := QuantumZipper.LoewnerAlgebra.isForwardSol_scale ha hU'
  have hT : (((V / a ^ 2).toNNReal : ℝ≥0) : ℝ) = V / a ^ 2 := Real.coe_toNNReal _ hVa.le
  have hs' : QuantumZipper.IsForwardSol (fun s : ℝ => g s.toNNReal) z
      (((V / a ^ 2).toNNReal : ℝ≥0) : ℝ) (fun t => U (a ^ 2 * t) / a) := by
    rw [hT]
    refine ⟨hs.1, fun t ht => ⟨(hs.2 t ht).1, ?_⟩⟩
    rw [(hs.2 t ht).2]
    simp only [mul_div_cancel_left₀ t ha2.ne', mul_div_cancel_left₀ _ ha.ne']
  refine h z ?_ ?_ ⟨_, hs'⟩
  · rw [hz, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos hζ ha
  · rw [hz, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_lt_iff₀ ha]
    linarith [mul_comm a ε]

end IGBlueprint.Lib.N20_2
