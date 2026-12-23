import IGBlueprint.Lib.N72_8FinTlgGlu
import IGBlueprint.Lib.N72_8FinRidCar
import IGBlueprint.Lib.N62_8FinRig
import IGBlueprint.Lib.N65_1FinSam

/-!
# Node 72.8, `Tsn.LocalGo`: the full set, and the common past on capacity times

`Smp`: what is used of a sample. `exists_smp`: a Borel set of such samples of full measure for every ready word. `Runs`: the strand of `Y` runs along the strand of `X`
through `Φ` on capacity times; `exists_runs`: this follows from `Fol`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (tr)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads Carrier later later_rst)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol FullS StS)
open IGBlueprint.Lib.N72_8Fin.Rid (tr_cont tr_inj Good)
open IGBlueprint.Lib.N59_1Fin (Tested exists_tested)

/-- What is used of a sample: tested, and good at almost every time. -/
structure Smp (C : Set Sample) (k : ℝ) (w : Word) (X : Stage) (g : HField) : Prop where
  base : Tested k C w X g
  ae : ∀ᵐ s : ℝ, 0 < s.toNNReal → ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life → Good C k w X g s.toNNReal

/-- **One full set of samples** for a carrier. -/
theorem exists_smp {k : ℝ} (hk : flowing k) {C : Set Sample} (hC : Carrier k C) :
    ∃ E : Set StS, FullS k E ∧ ∀ w X g, (w, (X, g)) ∈ E → Smp C k w X g := by
  obtain ⟨E₁, hE₁, hf₁, hT⟩ := exists_tested hk hC
  obtain ⟨E₂, hE₂, hf₂, hT₂⟩ := Rid.exists_rode (u := []) hk hC (fun i hi => absurd hi (by simp))
  have hm : Measurable fun p : Word × (Stage × HField) => ((p.1, ([] : WordLog)), p.2) := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  refine ⟨E₁ ∩ (fun p : Word × (Stage × HField) => ((p.1, ([] : WordLog)), p.2)) ⁻¹' E₂, ⟨hE₁.inter (hm hE₂), fun w hw => ?_⟩, fun w X g h => ⟨hT _ _ _ h.1, (hT₂ _ _ _ _ h.2).ae⟩⟩
  filter_upwards [hf₁ w hw, hf₂ w [] hw] with z a b using ⟨a, b⟩

/-- A carrier which is both rigid at the root and has the facts of the marked windows. -/
theorem exists_both {k : ℝ} (hk : flowing k) : ∃ C U : Set Sample, C ⊆ U ∧ N65_1Fin.MarkSet k U ∧ Carrier k C ∧ Rigid k C ∧ ∀ p ∈ C, Reads k p.1 p.2.2 := by
  obtain ⟨U, hU⟩ := N65_1Fin.exists_markSet hk
  obtain ⟨S, h1, h2, h3⟩ := N62_8Fin.rigidStep hk
  refine ⟨S ∩ U, U, inter_subset_right, hU, ⟨h1.1.inter hU.car.1, fun p hp => h1.2.1 p hp.1, fun w hw => ?_⟩, ?_, fun p hp => h3 p hp.1⟩
  · filter_upwards [h1.2.2 w hw, hU.car.2.2 w hw] with z a b using ⟨a, b⟩
  · intro w₁ w₂ c₁ c₂ g₁ g₂ a b
    exact h2 w₁ w₂ c₁ c₂ g₁ g₂ a.1 b.1

/-- **The strand of `Y` runs along the strand of `X`** through `Φ`, on capacity times. -/
structure Runs (Φ : ℂ → ℂ) (W : Set ℂ) (X Y : Stage) (μ : ℝ → ℝ) (a s₁ : ℝ) : Prop where
  low : 0 < a
  lt : a < s₁
  high : ENNReal.ofReal s₁ < X.life
  low' : 0 < μ a
  high' : ENNReal.ofReal (μ s₁) < Y.life
  cont : ContinuousOn μ (Icc a s₁)
  mono : StrictMonoOn μ (Icc a s₁)
  run : ∀ s ∈ Icc a s₁, tr X s ∈ W ∧ tr Y (μ s) = Φ (tr X s)

variable {w v : Word} {X Y : Stage} {Φ : ℂ → ℂ} {W : Set ℂ}

theorem Runs.later {μ : ℝ → ℝ} {a b s₁ : ℝ} (h : Runs Φ W X Y μ a s₁) (hb : b ∈ Ico a s₁) : Runs Φ W X Y μ b s₁ := by
  have hI : Icc b s₁ ⊆ Icc a s₁ := Icc_subset_Icc hb.1 le_rfl
  exact ⟨h.low.trans_le hb.1, hb.2, h.high, h.low'.trans_le (h.mono.monotoneOn ⟨le_rfl, h.lt.le⟩ ⟨hb.1, hb.2.le⟩ hb.1), h.high', h.cont.mono hI, h.mono.mono hI, fun s hs => h.run s (hI hs)⟩

/-- **From the relation of the paths to the capacity times.** -/
theorem exists_runs (hX : Reg w X) (hY : Reg v Y) (hΦ : ContinuousOn Φ W) (hi : InjOn Φ W) {τ τ' : ℝ → ℝ≥0}
    (A : N27_4Fin.Rides (boundaryPassage 0 0 X.path) X.η X.life τ) (A' : N27_4Fin.Rides (boundaryPassage 0 0 Y.path) Y.η Y.life τ')
    (hr : ∀ r ∈ Ico (0 : ℝ) 1, X.path.run r = pt (X.η (τ r))) (hr' : ∀ r ∈ Ico (0 : ℝ) 1, Y.path.run r = pt (Y.η (τ' r)))
    {o₁ o : ℝ} (ho : o ∈ Ioo (0 : ℝ) 1) (ho₁ : o₁ ∈ Ioo (0 : ℝ) o) {σ : ℝ → ℝ} (hF : Fol Φ W X Y σ (Icc o₁ o)) :
    ∃ μ a, Runs Φ W X Y μ a (τ o) ∧ μ (τ o) = τ' (σ o) := by
  obtain ⟨p, hp1, hp2⟩ := exists_between ho₁.2
  obtain ⟨f1, f2, f3, f4⟩ := hF
  have hsub : Icc p o ⊆ Icc o₁ o := Icc_subset_Icc hp1.le le_rfl
  have moo : o ∈ Icc o₁ o := ⟨ho₁.2.le, le_rfl⟩
  have mpo : p ∈ Icc o₁ o := ⟨hp1.le, hp2.le⟩
  have moI : o ∈ Ico (0 : ℝ) 1 := ⟨ho.1.le, ho.2⟩
  have p0 : 0 < p := ho₁.1.trans hp1
  have mpI : p ∈ Ico (0 : ℝ) 1 := ⟨p0.le, hp2.trans ho.2⟩
  have m0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have sp : 0 < σ p := (f3 ⟨le_rfl, ho₁.2.le⟩).1.trans_lt (f2 ⟨le_rfl, ho₁.2.le⟩ mpo hp1)
  have tp : (0 : ℝ) < τ p := by have := A.mono m0 mpI p0; rw [A.zero] at this; exact_mod_cast this
  have tp' : (0 : ℝ) < τ' (σ p) := by have := A'.mono m0 (f3 mpo) sp; rw [A'.zero] at this; exact_mod_cast this
  have tpo : ((τ p : ℝ≥0) : ℝ) < τ o := NNReal.coe_lt_coe.2 (A.mono mpI moI hp2)
  have tpo' : ((τ' (σ p) : ℝ≥0) : ℝ) < τ' (σ o) := NNReal.coe_lt_coe.2 (A'.mono (f3 mpo) (f3 moo) (f2 mpo moo hp2))
  have hX₁ : ENNReal.ofReal (τ o : ℝ) < X.life := by rw [ENNReal.ofReal_coe_nnreal]; exact A.lt o moI
  have hY₁ : ENNReal.ofReal (τ' (σ o) : ℝ) < Y.life := by rw [ENNReal.ofReal_coe_nnreal]; exact A'.lt _ (f3 moo)
  have trX : ∀ s : ℝ≥0, tr X s = X.η s := fun s => by show X.η _ = _; rw [Real.toNNReal_coe]
  have trY : ∀ s : ℝ≥0, tr Y s = Y.η s := fun s => by show Y.η _ = _; rw [Real.toNNReal_coe]
  have key : ∀ q ∈ Icc p o, X.η (τ q) ∈ W ∧ Y.η (τ' (σ q)) = Φ (X.η (τ q)) := fun q hq => by
    obtain ⟨z, hz, g1, g2⟩ := f4 q (hsub hq)
    rw [hr q ⟨p0.le.trans hq.1, hq.2.trans_lt ho.2⟩] at g1
    rw [hr' _ (f3 (hsub hq))] at g2
    have e1 : X.η (τ q) = z := OnePoint.coe_injective g1
    rw [e1]; exact ⟨hz, OnePoint.coe_injective g2⟩
  have back : ∀ s ∈ Icc (τ p : ℝ) (τ o), ∃ q ∈ Icc p o, ((τ q : ℝ≥0) : ℝ) = s := fun s hs => by
    refine intermediate_value_Icc hp2.le (NNReal.continuous_coe.comp_continuousOn (A.cont.mono fun q hq => ⟨p0.le.trans hq.1, hq.2.trans_lt ho.2⟩)) hs
  have kW : ∀ s ∈ Icc (τ p : ℝ) (τ o), tr X s ∈ W ∧ Φ (tr X s) ∈ tr Y '' Icc (τ' (σ p) : ℝ) (τ' (σ o)) := fun s hs => by
    obtain ⟨q, hq, rfl⟩ := back s hs
    rw [trX]
    refine ⟨(key q hq).1, τ' (σ q), ⟨?_, ?_⟩, by rw [trY]; exact (key q hq).2⟩
    · exact NNReal.coe_le_coe.2 (A'.mono.monotoneOn (f3 mpo) (f3 (hsub hq)) (f2.monotoneOn mpo (hsub hq) hq.1))
    · exact NNReal.coe_le_coe.2 (A'.mono.monotoneOn (f3 (hsub hq)) (f3 moo) (f2.monotoneOn (hsub hq) moo hq.2))
  obtain ⟨μ, k1, k2, k3, k4⟩ := Rid.exists_clock_on tpo.le (tr_cont hY).continuousOn (tr_inj hY tp'.le hY₁) (γ := fun s => Φ (tr X s))
    (hΦ.comp (tr_cont hX).continuousOn fun s hs => (kW s hs).1)
    (fun s hs s' hs' e => tr_inj hX tp.le hX₁ hs hs' (hi (kW s hs).1 (kW s' hs').1 e)) (fun s hs => (kW s hs).2) (by
      show tr Y _ = Φ (tr X _)
      rw [trX, trY]; exact (key o ⟨hp2.le, le_rfl⟩).2)
  exact ⟨μ, τ p, ⟨tp, tpo, hX₁, tp'.trans_le (k4 _ ⟨le_rfl, tpo.le⟩).1.1, by rw [k3]; exact hY₁, k1, k2, fun s hs => ⟨(kW s hs).1, (k4 s hs).2⟩⟩, k3⟩

end IGBlueprint.Lib.N72_8Fin.Tlg
