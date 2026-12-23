import IGBlueprint.Lib.N50_2FinLsp
import IGBlueprint.Lib.N57_2FinTwr
import IGBlueprint.Lib.N48_2FinPrjSlk
import IGBlueprint.Lib.N12_1FinDbl

/-!
# Node 50.2, `KerStep`: the reduction to one record

`RecStep`: for almost every field there is a record which reads the walls of the first label, and the conditional law given the record is as in `Fib`. No
law with fixed walls occurs in it. `kerStep_of`: then `KerStep` holds; the law `P` is the conditional law given the walls of the first label.

The record is: the walls of the two labels, the two depths, the two sides of the closing chord. Its law comes from two steps, both for the law `lawR` of the
plane field on the event that the first label is visited before the second one:
* `InnStep`: given the walls of the two labels and the depths, the field of the common disk has the law of the word of the depths;
* `LenStep`: given the walls, the field of the lower disk and the fields of all other lenses of the second label, the field of a lens in the upper disk is
  critical.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (flw J inR lawR rwa' cel_of inR_null enc dcd meas_enc meas_dcd dcd_enc Codd dd plain_neg)
open IGBlueprint.Lib.N57_2Fin (cond_ae cond_fibre Jc)
open IGBlueprint.Lib.N48_2Fin.Prj (slice_ker)

/-- **The record of a host.** -/
def RecStep : Prop := Inp → ∀ K z L R, narrow K → Rays K z L R → ∀ i j, z i ≠ z j →
  ∃ (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (V : PlaneField → S), Measurable V ∧
    (∃ ψ : S → Walls, ∀ᵐ h ∂lawR (dual K) (z i) (z j), ψ (V h) = wls (L i h) (R i h)) ∧
    ∀ η : Kernel S PlaneField, IsMarkovKernel η →
      (lawR (dual K) (z i) (z j)).map (fun h => (V h, h)) = (lawR (dual K) (z i) (z j)).map V ⊗ₘ η →
        ∀ᵐ h ∂lawR (dual K) (z i) (z j), (hst K z L R h i j).clean → Fib (hst K z L R h i j) (fun h' => hst K z L R h' i j) (η (V h))

theorem clean_ne {K : ℝ} {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {h : PlaneField} {i j : ℕ} (hc : (hst K z L R h i j).clean) : z i ≠ z j := fun e => by
  have h1 : (N32_3Fin.ctr (dual K) h).through (z i) < (N32_3Fin.ctr (dual K) h).through (z j) := hc.1
  rw [e] at h1; exact lt_irrefl _ h1

/-- The conditional law is a version for `Given`. -/
theorem given_cond {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} (hF : AEMeasurable F P) (hG : AEMeasurable G P) : Given P F G (condDistrib G F P) :=
  (N7_3Fin.cl_of_map_eq hF hG (compProd_map_condDistrib hF hG).symm).given

theorem kerStep_of (hR' : RecStep) (hs : SiteStep) : KerStep := by
  intro I Φ K z L R hK hR i j hΦ
  by_cases hij : z i = z j
  · exact ae_of_all _ fun h hc => absurd hij (clean_ne hc)
  have hk := flw hK.1
  have := fin_R hK (z i) (z j)
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have i2 : Nonempty PlaneField := ⟨0⟩
  have hC := cel_of I.h343 I.h344 hk (hR.two i) (z j)
  have hcd := codd_R I hK (hR.two i) (z j)
  have hnull := inR_null hk (hR.two i) (z j)
  obtain ⟨S, _, _, V, hV, ⟨ψ, hψ⟩, hF⟩ := hR' I K z L R hK hR i j hij
  set ν := lawR (dual K) (z i) (z j) with hν
  have hS : Nonempty S := ⟨V 0⟩
  -- the code of the walls
  obtain ⟨a, ha, hae⟩ := hC.given.1
  let W : PlaneField → N28_2Fin.RayStd × N28_2Fin.RayStd := fun h => enc (a h)
  have hW : Measurable W := meas_enc.comp ha
  have hWe : ∀ᵐ h ∂ν, dcd (W h) = wls (L i h) (R i h) := by
    filter_upwards [hae, hcd] with h h1 h2
    show dcd (enc (a h)) = _
    rw [← h1]; exact dcd_enc h2
  have i3 : Nonempty (N28_2Fin.RayStd × N28_2Fin.RayStd) := ⟨W 0⟩
  let η : Kernel S PlaneField := condDistrib id V ν
  have hη : ν.map (fun h => (V h, h)) = ν.map V ⊗ₘ η := (compProd_map_condDistrib hV.aemeasurable aemeasurable_id).symm
  have h1 := hF η inferInstance hη
  -- the laws given the walls
  have gW : Given ν W id (condDistrib id W ν) := given_cond hW.aemeasurable aemeasurable_id
  have gV : Given ν V id η := given_cond hV.aemeasurable aemeasurable_id
  have rV : Recovers ν V W := by
    obtain ⟨q, hq, -, hqV⟩ := AeFactor.ae_factor (P := ν) hV hW (ψ := fun s => enc (ψ s)) (by
      filter_upwards [hψ, hae] with h h2 h3
      show enc (a h) = enc (ψ (V h))
      rw [h2, ← h3])
    exact ⟨hV.aemeasurable, q, hq, hqV.mono fun h h4 => h4.symm⟩
  have gG : Given ν W (fun h => (hst K z L R h i j).g) fun _ => Word.bare.field K := by
    have h2 := N73_1Fin.given_map_right hC.given (φ := fun T : HField => -T) N34_5FinDsk.meas_neg
    have hp : IsProbabilityMeasure (Word.bare.field K) := N15_8Fin.isProb_field K _
    have h3 : (plainHeights (dual (dual K))).law.map (fun T : HField => -T) = Word.bare.field K := by
      rw [dd hK.1, ← plain_neg K, Measure.map_map N34_5FinDsk.meas_neg N34_5FinDsk.meas_neg]
      have : (fun T : HField => -T) ∘ (fun T : HField => -T) = id := funext fun T => neg_neg T
      rw [this, Measure.map_id]
    rw [h3] at h2
    exact N27_1Fin.given_congr (N36_2Fin.given_less h2 meas_enc) (hae.mono fun h h4 => congrArg enc h4)
  have hX : StdAe (ν.map W) := N26_1Fin.stdAe_std _
  have k1 := ae_of_ae_map hW.aemeasurable (slice_ker gW hX (r := V) (F := id) gV rV)
  have i4 : Nonempty HField := ⟨0⟩
  have i5 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hpB : IsProbabilityMeasure (Word.bare.field K) := N15_8Fin.isProb_field K _
  have k2 := ae_of_ae_map hW.aemeasurable (slice_ker gW hX (r := W) (F := fun h => (hst K z L R h i j).g)
    (K := Kernel.const _ (Word.bare.field K)) gG ⟨hW.aemeasurable, id, measurable_id, ae_of_all _ fun _ => rfl⟩)
  have k3 := cond_fibre (P := ν) hW
  have hall : ∀ᵐ h ∂ν, Φ h ∧ h ∈ inR (dual K) (z i) (z j) ∧ dcd (W h) = wls (L i h) (R i h) ∧ Lk K z L R h i j ∧
      ((hst K z L R h i j).clean → Site (hst K z L R h i j)) ∧
        ((hst K z L R h i j).clean → Fib (hst K z L R h i j) (fun h' => hst K z L R h' i j) (η (V h))) := by
    filter_upwards [ae_restrict_of_ae hΦ, ae_restrict_mem₀ hnull, hWe, ae_restrict_of_ae (lk_ae I hK hR hij),
      ae_restrict_of_ae (hs I K z L R hK hR), h1] with h a1 a2 a3 a4 a5 a6 using ⟨a1, a2, a3, a4, a5 i j, a6⟩
  have k4 := cond_ae (P := ν) hW hall
  have key : ∀ᵐ h₀ ∂ν, (hst K z L R h₀ i j).clean →
    ∃ (P : Measure PlaneField) (S : Type) (_ : MeasurableSpace S) (_ : StandardBorelSpace S) (V : PlaneField → S) (η : Kernel S PlaneField),
      IsProbabilityMeasure P ∧ IsMarkovKernel η ∧ Measurable V ∧
      P.map (fun h => (V h, h)) = P.map V ⊗ₘ η ∧
      HasLawOn P (fun h => (hst K z L R h i j).g) (Word.bare.field K) ∧
      ∀ᵐ h ∂P, Φ h ∧ (hst K z L R h i j).clean ∧ (hst K z L R h i j).q = (hst K z L R h₀ i j).q ∧
        Fib (hst K z L R h i j) (fun h' => hst K z L R h' i j) (η (V h)) := by
    filter_upwards [k1, k2, k3, k4, hall] with h₀ g1 g2 g3 g4 ⟨_, b2, b3, b4, b5, _⟩ hc
    have hP : IsProbabilityMeasure (condDistrib id W ν (W h₀)) := inferInstance
    refine ⟨condDistrib id W ν (W h₀), S, inferInstance, inferInstance, V, η, hP, inferInstance, hV, ?_, ⟨g2.2.1, ?_⟩, ?_⟩
    · exact N12_1Fin.CL.map_eq (N7_3Fin.cl_of_given g1 (K := η) (ae_of_all _ fun _ => rfl))
    · exact N48_2Fin.Prj.law_const (g2 : Given _ _ _ fun _ => Word.bare.field K)
    · filter_upwards [g3, g4] with h c1 ⟨d1, d2, d3, d4, d5, d6⟩
      have e : wls (L i h) (R i h) = wls (L i h₀) (R i h₀) := by rw [← d3, ← b3, c1]
      have hc' : (hst K z L R h i j).clean := by
        refine ⟨d4.iff.1 d2, ?_⟩
        have h2 : (diskAt (dual K) (wls (L i h₀) (R i h₀)) .right (z j - z i)).cleanUpper (dual K) (z i) (wls (L i h₀) (R i h₀)) := hc.2
        rw [← e] at h2
        exact h2
      refine ⟨d1, hc', ?_, d6 hc'⟩
      rw [q_tgt hc' (d5 hc'), q_tgt hc (b5 hc)]
      exact congrArg (tgt (dual K) (z i) (z j)) e
  filter_upwards [(ae_restrict_iff'₀ hnull).1 key, lk_ae I hK hR hij] with h₀ g1 g2 hc
  exact g1 (g2.iff.2 hc.1) hc

/-! ### The two steps -/

/-- The walls of the two labels. -/
def wal2 (L R : ℕ → PlaneField → Ray) (i j : ℕ) (h : PlaneField) : Walls × Walls := (wls (L i h) (R i h), wls (L j h) (R j h))

/-- The lens of the label `u` at the point `p`, read from the walls `W` of `u`. -/
def lnA (k : ℝ) (u : ℂ) (W : Walls) (p : ℂ) : Lens := diskAt k W .left (p - u)

/-- The point `p` is in a lens of the label `u`. -/
def AtL (k : ℝ) (u : ℂ) (W : Walls) (p : ℂ) : Prop := (lnA k u W p).atWalls k W .left ∧ (lnA k u W p).scaled ∧ p ∈ points ((lnA k u W p).window u)

/-- The point `p` is in a lens of `u` which is in the upper disk of the label `z` at `u`. The walls of `z` are `W.1`, those of `u` are `W.2`. -/
def InU (k : ℝ) (z u : ℂ) (W : Walls × Walls) (p : ℂ) : Prop :=
  AtL k u W.2 p ∧ onSphere ((lnA k u W.2 p).window u) ⊆ onSphere ((diskAt k W.1 .right (u - z)).window z)

/-- **The law of the field of the common disk** given the walls of the two labels and the two depths. The depths and the field are read from the walls and
the field of the lower disk. -/
def InnStep : Prop := Inp → ∀ K z L R, narrow K → Rays K z L R → ∀ i j, z i ≠ z j →
  ∃ (e : PlaneField → Side → ℝ) (f : PlaneField → HField) (κ : (Walls × Walls) × (Side → ℝ) → Measure HField),
    Given (lawR (dual K) (z i) (z j)) (fun h => (wal2 L R i j h, e h)) f κ ∧
    Recovers (lawR (dual K) (z i) (z j)) (fun h => (wal2 L R i j h, (hst K z L R h i j).v)) (fun h => (e h, f h)) ∧
    ∀ᵐ h ∂lawR (dual K) (z i) (z j), (hst K z L R h i j).clean →
      e h = depth (hst K z L R h i j) ∧ f h = field (hst K z L R h i j) ∧ κ (wal2 L R i j h, e h) = (word (hst K z L R h i j)).field K

/-- **The law of the field of a lens in the upper disk**, given the walls of the two labels, the field of the lower disk and the fields of all other lenses
of the second label. -/
def LenStep : Prop := Inp → ∀ K z L R, narrow K → Rays K z L R → ∀ i j, z i ≠ z j → ∀ (p : ℕ → ℂ) (n : ℕ),
  NullMeasurableSet {h | InU (dual K) (z i) (z j) (wal2 L R i j h) (p n)} (lawR (dual K) (z i) (z j)) ∧
  Given ((lawR (dual K) (z i) (z j)).restrict {h | InU (dual K) (z i) (z j) (wal2 L R i j h) (p n)})
    (fun h => ((wal2 L R i j h, (hst K z L R h i j).v), fun r => if AtL (dual K) (z j) (wal2 L R i j h).2 (p r) ∧
      (lnA (dual K) (z j) (wal2 L R i j h).2 (p r)).window (z j) ≠ (lnA (dual K) (z j) (wal2 L R i j h).2 (p n)).window (z j) then
        low (hst K z L R h i j) (lnA (dual K) (z j) (wal2 L R i j h).2 (p r)) else 0))
    (fun h => low (hst K z L R h i j) (lnA (dual K) (z j) (wal2 L R i j h).2 (p n))) fun _ => Jc K

end IGBlueprint.Lib.N50_2Fin
