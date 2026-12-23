import IGBlueprint.Lib.N78_McoLim
import IGBlueprint.Lib.N78_McoLoc
import IGBlueprint.Lib.N4_5ZR

/-!
# Node 78.1, `TwoRaysStep`, from the thinness of one complete seed line

`SeedThinStep` (open): the neighbourhoods of a complete seed line have small area on compact sets. `twoRaysStep_of`: with it the two complete seed lines are a
local set and the harmonic part has the boundary values of the word. Everything else (kernel, trace of the limit path, mean on all tests, walls) is proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mco

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

/-- **Open.** On compact sets of the half-plane the `ε`-neighbourhood of a complete seed line has area at most a random constant times a random positive
power of `ε`. The same for the boundary line is `E3.ThinTraceStep`. -/
def SeedThinStep : Prop :=
  ∀ q : ℝ, flowing q → ∀ (w : Word) (z : ℂ), z ∈ H → ∀ θ : ℝ, ∀ᵐ h ∂w.field q, ThinIn (seedCurve q w z θ h).finiteTrace

/-- Two thin sets together are thin. -/
theorem ThinIn.union {A B : Set ℂ} (hA : ThinIn A) (hB : ThinIn B) : ThinIn (A ∪ B) := by
  intro K hK hKH
  obtain ⟨a, C, ha, h1⟩ := hA K hK hKH
  obtain ⟨b, D, hb, h2⟩ := hB K hK hKH
  refine ⟨min a b, |C| + |D|, lt_min ha hb, fun ε hε => ?_⟩
  have key : ∀ {c E : ℝ}, min a b ≤ c → E * ε ^ c ≤ |E| * ε ^ min a b := fun {c E} hc =>
    (mul_le_mul_of_nonneg_right (le_abs_self E) (Real.rpow_nonneg hε.1.le _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hc) (abs_nonneg E))
  have hs : nearSet K (A ∪ B) ε ⊆ nearSet K A ε ∪ nearSet K B ε := by
    rintro z ⟨hz, y, hy | hy, hd⟩
    · exact Or.inl ⟨hz, y, hy, hd⟩
    · exact Or.inr ⟨hz, y, hy, hd⟩
  calc volume (nearSet K (A ∪ B) ε) ≤ volume (nearSet K A ε) + volume (nearSet K B ε) := (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (|C| * ε ^ min a b) + ENNReal.ofReal (|D| * ε ^ min a b) :=
        add_le_add ((h1 ε hε).trans (ENNReal.ofReal_le_ofReal (key (min_le_left _ _))))
          ((h2 ε hε).trans (ENNReal.ofReal_le_ofReal (key (min_le_right _ _))))
    _ = _ := by
        have := Real.rpow_nonneg hε.1.le (min a b)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

/-- The set drawn by two rays, read from the rays. -/
def twoSet (zm zh : ℂ) (k : Ray × Ray) : Set ℂ := (N62_2Fin.curveOf zm k.1).finiteTrace ∪ (N62_2Fin.curveOf zh k.2).finiteTrace

theorem twoSet_meas (zm zh : ℂ) {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {k | Disjoint (twoSet zm zh k) O} := by
  have h1 : ∀ z : ℂ, MeasurableSet {g : Ray | Disjoint (N62_2Fin.curveOf z g).finiteTrace O} := fun z => by
    have h := (N62_2Fin.measurable_curveOf z) (N4_5ZR.measurableSet_meet hO).compl
    convert h using 1
    ext g
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  have h2 := (measurable_fst (h1 zm)).inter (measurable_snd (α := Ray) (h1 zh))
  convert h2 using 1
  ext k
  simp only [twoSet, mem_ofPred_eq, disjoint_union_left, mem_inter_iff, mem_preimage]

theorem twoSet_open (zm zh : ℂ) (k : Ray × Ray) : IsOpen (H \ twoSet zm zh k) :=
  QuantumZipper.isOpen_H.sdiff ((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _))

/-- **Two complete seed lines are a local set**, for each word and all angles. -/
theorem two_local (hT : SeedThinStep) {q : ℝ} (hq : flowing q) (w : Word) {zm zh : ℂ} (hm : zm ∈ H) (hh : zh ∈ H) (α β : ℝ) :
    let K := fun h : HField => (seedLine q w zm α h, seedLine q w zh β h)
    let T := fun k : Ray × Ray => (Ray.limitPath hWin zm k.1).finiteTrace ∪ (Ray.limitPath hWin zh k.2).finiteTrace
    ∃ g : Ray × Ray → ℂ → ℝ, LocalLines (w.field q) id K T g ∧ ∀ᵐ h ∂w.field q, WallValues q w (T (K h)) (g (K h)) := by
  intro K T
  have hK : Measurable K := (N78_Msp.seedLine_all hq w hm α).1.prodMk (N78_Msp.seedLine_all hq w hh β).1
  have hz : ∀ i, (![zm, zh] : Fin 2 → ℂ) i ∈ H := fun i => by fin_cases i <;> assumption
  obtain ⟨M, hG, hH⟩ := rays_kernel (w := w) (z := ![zm, zh]) (θ := ![α, β]) hq hz
  have hsig : readSigma (w.field q) (rays q w ![zm, zh] ![α, β]) = readSigma (w.field q) K := by
    refine le_antisymm (N26_1Fin.readSigma_mono (f := fun k : Ray × Ray => (![k.1, k.2] : Fin 2 → Ray)) ?_ (ae_of_all _ fun h => ?_))
      (N26_1Fin.readSigma_mono (f := fun g : Fin 2 → Ray => (g 0, g 1)) ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) (ae_of_all _ fun h => rfl))
    · refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      · exact measurable_fst
      · exact measurable_snd
    · funext i
      fin_cases i <;> rfl
  have hTS : ∀ᵐ h ∂w.field q, T (K h) = twoSet zm zh (K h) := by
    filter_upwards [seedCurve_eq (w := w) (θ := α) hq hm, seedCurve_eq (w := w) (θ := β) hq hh] with h a b
    show _ = (N62_2Fin.curveOf zm (seedLine q w zm α h)).finiteTrace ∪ (N62_2Fin.curveOf zh (seedLine q w zh β h)).finiteTrace
    rw [a, b]
    rfl
  have hD : ∀ᵐ h ∂w.field q, H \ drawn ![zm, zh] (rays q w ![zm, zh] ![α, β] h) = H \ twoSet zm zh (K h) := by
    filter_upwards [hTS, seed_trace (w := w) (θ := α) hq hm, seed_trace (w := w) (θ := β) hq hh] with h a b c
    rw [← a]
    ext y
    refine and_congr_right fun hy => not_congr ?_
    have b' : y ∈ (Ray.limitPath hWin zm (K h).1).finiteTrace ↔ y ∈ Ray.rangeAt hWin zm (K h).1 := by
      have := Set.ext_iff.1 b y
      exact ⟨fun h1 => (this.1 ⟨h1, hy⟩).1, fun h1 => (this.2 ⟨h1, hy⟩).1⟩
    have c' : y ∈ (Ray.limitPath hWin zh (K h).2).finiteTrace ↔ y ∈ Ray.rangeAt hWin zh (K h).2 := by
      have := Set.ext_iff.1 c y
      exact ⟨fun h1 => (this.1 ⟨h1, hy⟩).1, fun h1 => (this.2 ⟨h1, hy⟩).1⟩
    show _ ↔ y ∈ _ ∪ _
    rw [mem_union, b', c', drawn, mem_iUnion, Fin.exists_fin_two]
    rfl
  rw [hsig] at hG
  obtain ⟨g, ⟨h1, L', h2, h3, h4⟩, h5⟩ := local_of_kernel (M := M) hK (fun O hO => twoSet_meas zm zh hO) (twoSet_open zm zh)
    ⟨hG.1, hG.2.1, fun φ => (hG.2.2 φ).trans (by filter_upwards [hD] with h a; rw [a])⟩
    (by filter_upwards [hH, hD] with h a b; rw [← b]; exact a.1)
    (by filter_upwards [hTS, hT q hq w zm hm α, hT q hq w zh hh β] with h a b c; rw [← a]; exact b.union c)
  refine ⟨g, ⟨?_, L', h2, h3, h4.1, h4.2.1, fun φ => (h4.2.2 φ).trans ?_⟩, ?_⟩
  · filter_upwards [h1, hTS] with h a b
    rw [b]; exact a
  · filter_upwards [h3, hTS] with h a b
    rw [a, b]
  · filter_upwards [h5, hTS] with h a b
    rw [b]; exact a

/-- **`TwoRaysStep`** from the thinness of one seed line. -/
theorem twoRaysStep_of (hT : SeedThinStep) : TwoRaysStep := fun p hp j σ _ _ hm hh =>
  two_local hT hp.1 (movingWord p j) hm hh 0 (turn p j σ)

end IGBlueprint.Lib.N78_Mco
