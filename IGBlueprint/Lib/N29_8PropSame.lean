import IGBlueprint.Lib.N29_8PropIdx
import IGBlueprint.Lib.N29_7FinRec
import IGBlueprint.Lib.N28_4FinTwin
import IGBlueprint.Lib.N43_1FinTwin

/-!
# Node 29.8, proper domains: rays with the same stopped trace

`Same U V γ e`: the ray `γ` of the domain `U` and the plane ray `e` have the same positions until they leave the
window `V`. `same_of_exit`: this follows from equal stopped traces. `cmp_of_turns`: the lines of the two rays agree
in the sense of `Cmp`, once the number of turns is known. `past_compact`, `exists_window`: compact sets.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

/-- The positions agree until the exit from `V`. -/
def Same (U V : Window) (γ : Ray) (η : ℝ → ℂ) : Prop :=
  ∃ τ ∈ Alive U γ, (∀ q ≤ τ, η q = posAt U γ q) ∧ posAt U γ τ ∉ points V ∧ ∀ q < τ, posAt U γ q ∈ points V

variable {U V : Window} {γ δ : Ray} {p : Seed} {e : PlaneRay}

/-- **Equal stopped traces.** -/
theorem same_of_exit (hrg : Rg p U γ) (hfi : N28_2Fin.Fine U γ) (h0 : (0 : ℂ) ∈ points V)
    (hV : insideCompactly V U) (he : N28_4Fin.Nice e)
    (h : (Ray.stop U V γ).exitPath V = e.exitPath V) : Same U V γ e.η := by
  obtain ⟨N, hN⟩ := exists_level hrg.ex hV
  have hadm := hrg.adm_stop h0 hV
  set e1 := Ray.stop U V γ with he1
  have hstop : e1 = (γ N).exitRay V := hrg.stop_eq h0 hV (subset_closure.trans hN)
  have hNl := (hrg.adm N).leaves
  have hNout : (γ N).η ((γ N).exitTime (exhauster U N)) ∉ points V :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : Leaves V (γ N) :=
    leaves_of h0 (hrg.adm N).tendsto (hrg.adm N).continuous_η ⟨_, hNout⟩
  set T := (γ N).exitTime V with hT
  have hTe : T ≤ Ray.endTime U γ N := exitTime_le h0 (hrg.adm N).tendsto hNout
  have hT1 : e1.exitTime V = T := by
    rw [hstop]; exact exitTime_congr (SamePast.absolute (γ N) _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = posAt U γ q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (γ N).η (min T q) = _
    rw [min_eq_right hq]
  have hgeo : e1.geometricTo T := by
    have := hadm.geometricTo_le le_rfl
    rwa [hT1] at this
  have hpre : e1.prefixTo T = e.prefixTo (e.exitTime V) := by rw [← hT1]; exact h
  refine ⟨T, ⟨N, hTe⟩, fun q hq => ?_, ?_, fun q hq => ?_⟩
  · rw [← heη q hq]
    exact (N26_1Fin.match_time hgeo (he.full.can.2 _).1 hpre hq).2.symm
  · rw [(hfi.walks.read hTe).2]; exact hNW.1
  · rw [(hfi.walks.read (hq.le.trans hTe)).2]; exact hNW.2 q hq

/-- **Lines with a known number of turns.** -/
theorem cmp_of_turns {U' : Window} (h : N28_2Fin.Fine U γ) (h' : N28_2Fin.Fine U' δ) {T : ℝ} (hT : T ∈ Alive U γ)
    (hT' : T ∈ Alive U' δ) {M : ℤ}
    (hM : ∀ t ≤ T, Ray.logPath U γ t = deck M (Ray.logPath U' δ t)) (θ : ℝ) (j : ℤ) :
    Cmp (Passage.logLine U γ p θ j) (Passage.logLine U' δ p θ j) (tn M) T := by
  have hpos : ∀ t ≤ T, (deck j ∘ Ray.logPath U' δ) t = (deck j ∘ Ray.logPath U γ) t - tn M := fun t ht => by
    show deck j _ = deck j _ - _
    rw [hM t ht]; unfold deck tn; ring
  exact ⟨fun t ht => low_alive hT ht, fun t ht => low_alive hT' ht, (h.logArc j).inj, hpos,
    fun s t hst ht => secants_eq (h.logArc j) (h'.logArc j) hT hT' hpos hst ht⟩

theorem exp_line {θ : ℝ} {j : ℤ} (h : N28_2Fin.Fine U γ) {t : ℝ} (ht : t ∈ Alive U γ) :
    Complex.exp ((Passage.logLine U γ p θ j).pos t) = posAt U γ t := by
  show Complex.exp (deck j (Ray.logPath U γ t)) = _
  rw [N29_1.exp_deck, h.walks.exp_logPath ht (h.ne_zero ht)]

/-- The past of a live time is in a compact subset of the domain. -/
theorem past_compact {θ : ℝ} (hrg : Rg p U γ) (h : N28_2Fin.Fine U γ) :
    ∀ T ∈ (Passage.logLine U γ p θ 0).I, ∃ K ⊆ points U, IsCompact K ∧
      ∀ u ≤ T, Complex.exp ((Passage.logLine U γ p θ 0).pos u) ∈ K := by
  intro T hT
  obtain ⟨n, hn, -, hpos⟩ := h.at_live (T := T) hT
  refine ⟨(γ n).trace T, ?_, (hrg.adm n).compact_trace T, fun u hu => ?_⟩
  · rintro _ (rfl | ⟨q, hq, rfl⟩)
    · exact subset_closure.trans (hrg.ex.1 n).1.2.2.2 (hrg.ex.1 n).1.1
    · exact h.walks.inside n q (le_trans hq hn)
  · rw [exp_line h (low_alive hT hu), hpos u hu]; exact Or.inr ⟨u, hu, rfl⟩

/-- **The countable family of windows sees every compact set.** -/
theorem exists_window (hex : Exhausts U (exhauster U)) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∃ a b, Pr (cw a) (cw b) ∧ insideCompactly (cw b) U ∧ K ⊆ points (cw a) := by
  have hmono : Monotone fun n => points (exhauster U n) := monotone_nat_of_le_succ fun n =>
    subset_closure.trans (hex.1 n).2.2
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ (fun n => (exhauster U n).isOpen) (hKU.trans hex.2.symm.subset)
    hmono.directed_le
  obtain ⟨⟨h0, hc, hcc, hcU⟩, -⟩ := hex.1 n
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw hcc hc.closure U.isOpen hcU
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure U.isOpen ha3
  exact ⟨a, b, ⟨ha1 (subset_closure h0), ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩, ⟨compact_cw b, hb3⟩,
    hn.trans (subset_closure.trans ha1)⟩

end IGBlueprint.Lib.N29_8Prop
