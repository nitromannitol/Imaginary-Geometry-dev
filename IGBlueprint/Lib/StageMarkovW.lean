import IGBlueprint.Lib.StageMarkov
import IGBlueprint.Lib.N61_1U

/-!
# The chordal law of a restarted word, read off the killed-history kernel

(M1) of card 0352/0320: for ordered separated positions `s`, the word `wd w s` with marks at `s` and
the weights of `w` has chordal law `(histLaw q w.ρL w.ρR s).map (pathOf ∘ Ψ w)`.

* `N2_1.ae_killed_eq_of`: `ae_killed_eq` for an evolution with arbitrary start positions.
* `evol_reindex`: an integrated evolution can be reindexed along equal lengths.
* `chordal_wd`: the bridge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_1

open IGBlueprint
open InteractingSLE.LawUnique (HistorySpace DrivingValue killedHistory upperDyadic dyadicTime)

/-- `ae_killed_eq` for the driver and lifetime, for an evolution of the weights of `w` from any
start positions (the frozen force values of `Ψ w` use the marks of `w`, the driver does not). -/
theorem ae_killed_eq_of {q : ℝ} (hq : 0 < q) {w : Word} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ} {xL : Fin w.left.length → ℝ} {xR : Fin w.right.length → ℝ}
    (hE : InteractingSLE.IsIntegratedSLEEvolution q xL xR w.ρL w.ρR P F
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).left w i t) (fun i t ω => (X ω).right w i t) B
      (Drive.life ∘ X)) :
    ∀ᵐ ω ∂P, ((X ω).killed w).W = (Ψ w (kh w X ω)).W ∧
      ((X ω).killed w).life = (Ψ w (kh w X ω)).life := by
  filter_upwards [hE.2.2.2.2,
    InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hq] with ω hp hl
  have hv : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → hval (kh w X ω) t =
      ((X ω).W t, fun i => (X ω).left w i t, fun j => (X ω).right w j t) := by
    intro t ht
    have hU : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < (X ω).life} :=
      isOpen_lt ENNReal.continuous_coe continuous_const
    have hc : ContinuousAt (fun s : ℝ≥0 =>
        ((X ω).W s, fun i => (X ω).left w i s, fun j => (X ω).right w j s)) t :=
      (hp.2.2.2.1.prodMk ((continuousOn_pi.2 hp.2.2.2.2.1).prodMk
        (continuousOn_pi.2 hp.2.2.2.2.2.1))).continuousAt (hU.mem_nhds ht)
    have hd := InteractingSLE.LawUnique.tendsto_dyadicTime_upperDyadic t
    have hev : ∀ᶠ n in atTop, (dyadicTime (upperDyadic t n) : ℝ≥0∞) < (X ω).life :=
      (tendsto_order.1 ((ENNReal.continuous_coe.tendsto t).comp hd)).2 _ ht
    unfold hval
    refine Tendsto.limUnder_eq ((hc.tendsto.comp hd).congr' (hev.mono fun n hn => ?_))
    show _ = (if (dyadicTime (upperDyadic t n) : ℝ≥0∞) < (X ω).life then _ else 0)
    rw [if_pos hn]
    rfl
  have hlim : ∀ y : ℝ≥0, 0 < y → (y : ℝ≥0∞) = (X ω).life →
      ∃ (w₀ : ℝ) (vL₀ : Fin w.left.length → ℝ) (vR₀ : Fin w.right.length → ℝ),
        Tendsto (fun t => ((X ω).W t, fun i => (X ω).left w i t, fun j => (X ω).right w j t))
          (𝓝[<] y) (𝓝 (w₀, vL₀, vR₀)) := fun y hy hT => by
    obtain ⟨a, b, c, h, -⟩ := hl y hy hT
    exact ⟨a, b, c, h⟩
  refine ⟨funext fun t => ?_, rfl⟩
  unfold Ψ
  simp only [Drive.killed, StageLaw.driveOf, StageLaw.mkDrive]
  by_cases h1 : (t : ℝ≥0∞) < (X ω).life
  · have h2 : (t : ℝ≥0∞) < (kh w X ω).1 := h1
    rw [if_pos h1]
    refine Eq.trans ?_ (if_pos h2).symm
    refine (frz_agree hp.2.2.2.1 (fun t ht => congrArg Prod.fst (hv t ht)) (fun _ => hp.1)
      (fun y hy hT => ?_) t h1).symm
    obtain ⟨a, _, _, h⟩ := hlim y hy hT
    exact ⟨a, (continuous_fst.tendsto _).comp h⟩
  · have h2 : ¬ (t : ℝ≥0∞) < (kh w X ω).1 := h1
    rw [if_neg h1]
    exact (if_neg h2).symm

end IGBlueprint.Lib.N2_1

namespace IGBlueprint.Lib.StageMarkov

open IGBlueprint InteractingSLE.LawUnique IGBlueprint.Lib.N2_1

/-- An integrated evolution reindexed along equal lengths. -/
theorem evol_reindex {a : ℝ} {n n' m m' : ℕ} (h : n' = n) (h' : m' = m)
    {xL ρL : Fin n → ℝ} {xR ρR : Fin m → ℝ} {xL' ρL' : Fin n' → ℝ} {xR' ρR' : Fin m' → ℝ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin n → ℝ≥0 → Ω → ℝ} {VR : Fin m → ℝ≥0 → Ω → ℝ}
    {VL' : Fin n' → ℝ≥0 → Ω → ℝ} {VR' : Fin m' → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hxL : ∀ i, xL' i = xL (Fin.cast h i)) (hxR : ∀ j, xR' j = xR (Fin.cast h' j))
    (hρL : ∀ i, ρL' i = ρL (Fin.cast h i)) (hρR : ∀ j, ρR' j = ρR (Fin.cast h' j))
    (hVL : ∀ i, VL' i = VL (Fin.cast h i)) (hVR : ∀ j, VR' j = VR (Fin.cast h' j))
    (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P F W VL VR B ζ) :
    InteractingSLE.IsIntegratedSLEEvolution a xL' xR' ρL' ρR' P F W VL' VR' B ζ := by
  subst h h'
  have c : ∀ {k : ℕ} (i : Fin k), Fin.cast rfl i = i := fun i => Fin.ext rfl
  have e1 : xL' = xL := funext fun i => (hxL i).trans (congrArg xL (c i))
  have e2 : xR' = xR := funext fun i => (hxR i).trans (congrArg xR (c i))
  have e3 : ρL' = ρL := funext fun i => (hρL i).trans (congrArg ρL (c i))
  have e4 : ρR' = ρR := funext fun i => (hρR i).trans (congrArg ρR (c i))
  have e5 : VL' = VL := funext fun i => (hVL i).trans (congrArg VL (c i))
  have e6 : VR' = VR := funext fun i => (hVR i).trans (congrArg VR (c i))
  subst e1 e2 e3 e4 e5 e6
  exact hE

/-- The word with marks at the positions `s` and the weights of `w`. -/
def wd (w : Word) (s : St w.left.length w.right.length) : Word :=
  ⟨List.ofFn fun i => (s.1 i, w.ρL i), List.ofFn fun j => (s.2 j, w.ρR j)⟩

variable {w : Word} {s : St w.left.length w.right.length}

theorem length_left_wd : (wd w s).left.length = w.left.length := List.length_ofFn
theorem length_right_wd : (wd w s).right.length = w.right.length := List.length_ofFn

theorem xL_wd (i : Fin (wd w s).left.length) : (wd w s).xL i = s.1 (Fin.cast length_left_wd i) :=
  congrArg Prod.fst (List.get_ofFn (fun i => (s.1 i, w.ρL i)) i)

theorem xR_wd (j : Fin (wd w s).right.length) :
    (wd w s).xR j = s.2 (Fin.cast length_right_wd j) :=
  congrArg Prod.fst (List.get_ofFn (fun j => (s.2 j, w.ρR j)) j)

theorem ρL_wd (i : Fin (wd w s).left.length) :
    (wd w s).ρL i = w.ρL (Fin.cast length_left_wd i) := by
  have h := congrArg Prod.snd (List.get_ofFn (fun i => (s.1 i, w.ρL i)) i)
  exact h

theorem ρR_wd (j : Fin (wd w s).right.length) :
    (wd w s).ρR j = w.ρR (Fin.cast length_right_wd j) := by
  have h := congrArg Prod.snd (List.get_ofFn (fun j => (s.2 j, w.ρR j)) j)
  exact h

/-- The killing only reads the lengths of the word. -/
theorem killed_wd (a : Drive) : a.killed (wd w s) = a.killed w := by
  have hl : (wd w s).left.length = w.left.length := length_left_wd
  have hr : (wd w s).right.length = w.right.length := length_right_wd
  unfold Drive.killed
  congr 1
  funext side i t
  cases side <;> simp [Word.atSide, Side.select, hl, hr]

/-- The path of a drive only reads its driver and lifetime. -/
theorem pathOf_congr {b b' : Drive} (hW : b.W = b'.W) (hl : b.life = b'.life) :
    N61_1.pathOf b = N61_1.pathOf b' := by
  unfold N61_1.pathOf
  refine congrArg Curve.ofRaw (N61_1.raw_congr ?_ hl)
  show StageLaw.ctrace b = StageLaw.ctrace b'
  unfold StageLaw.ctrace
  rw [hW, hl]

theorem ordered_wd (hs : s ∈ GoodStart) : (wd w s).ordered := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := hs
  unfold Word.ordered InteractingSLE.IsOrderedForceWord
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [xL_wd, xL_wd]
    exact h1 (show Fin.cast _ i ≤ Fin.cast _ j from hij)
  · rw [xL_wd]; exact h2 _
  · rw [xR_wd, xR_wd]
    exact h3 (show Fin.cast _ i ≤ Fin.cast _ j from hij)
  · rw [xR_wd]; exact h4 _

/-- **(M1) The chordal law of the word at the positions `s` is read off the history kernel.** -/
theorem chordal_wd {q : ℝ} (hq : 0 < q) (hs : s ∈ GoodStart) :
    chordal q (wd w s) = (histLaw q w.ρL w.ρR s).map (N61_1.pathOf ∘ Ψ w) := by
  have hw' := ordered_wd hs
  have hS : IsStageLaw q (wd w s) (stageLaw q (wd w s)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hq hw')
  obtain ⟨e, X, F, B, hEv, hE⟩ :=
    N61_1.map_path_eq hq hS (PathMeasurable.aemeasurable_path hq hw')
  haveI := hEv.1
  have hE' : InteractingSLE.IsIntegratedSLEEvolution q s.1 s.2 w.ρL w.ρR e.law F
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).left w i t) (fun j t ω => (X ω).right w j t) B
      (Drive.life ∘ X) :=
    evol_reindex (length_left_wd (s := s)).symm (length_right_wd (s := s)).symm
      (fun i => by rw [xL_wd]; rfl) (fun j => by rw [xR_wd]; rfl)
      (fun i => by rw [ρL_wd]; rfl) (fun j => by rw [ρR_wd]; rfl)
      (fun i => by rfl) (fun j => by rfl) hEv.2
  have hk := ae_killed_eq_of hq hE'
  have hm : Measurable (kh w X) :=
    measurable_killedHistory
      (InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE')
  have hH := histLaw_eq_map hq hs hE'
  show (stageLaw q (wd w s)).map Stage.path = _
  rw [hE]
  calc (e.law.map fun ω => (X ω).killed (wd w s)).map N61_1.pathOf =
        e.law.map (fun ω => N61_1.pathOf ((X ω).killed (wd w s))) :=
        AEMeasurable.map_map_of_aemeasurable N61_1.measurable_pathOf.aemeasurable
          (N2_1.aemeasurable_killed hq hEv)
    _ = e.law.map (fun ω => N61_1.pathOf (Ψ w (kh w X ω))) := by
        refine Measure.map_congr ?_
        filter_upwards [hk] with ω h
        rw [killed_wd]
        exact pathOf_congr h.1 h.2
    _ = _ := by
        rw [← hH, Measure.map_map (N61_1.measurable_pathOf.comp (measurable_Ψ w)) hm]
        try rfl

end IGBlueprint.Lib.StageMarkov
