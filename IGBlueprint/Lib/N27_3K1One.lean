import IGBlueprint.Lib.N27_3K1Own
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N25_4FinSel
import IGBlueprint.Lib.N30_2RecordedMean

/-!
# Node 27.3, piece K1: the field given the past of one ray

`one_ray`: given the record of one ordinary ray stopped before the exit from a window of the exhaustion, the
field has a Green conditional law off the past, whose mean is harmonic there and agrees with the mean of
one ray alone (`ownMean`) at the prime end of the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N27_3Fin LQGMetric
open IGBlueprint.Lib.N22_1Fin (Good Adm)
open IGBlueprint.Lib.N25_1Fin (Rg ExitLaws exitLaws_of rg_proper mem_around)
open IGBlueprint.Lib.N28_2Fin (bk bk_apply mass_bk maps_around around_maps measurable_moveField)

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ} {z : ℂ} {θ : ℝ}
  {h : Ω → Fld U} {γ : Ω → Ray}

theorem sample_law (hU : U ≠ ⊤) {p : Seed} (hs : RaySample (.proper U m) p P z θ h γ) :
    HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * p.σ) (h x)))
      (maximal p (around U z) fun w => m (w + z) + θ * p.σ) := by
  have h1 := hs.2.2
  exact (ite_eq_right (show (Background.proper U m).U ≠ ⊤ from hU) ▸ h1 : HasLawOn P _ _)

/-- `properData` without the origin. -/
def Dom (U : Window) (m : ℂ → ℝ) : Prop :=
  Greenian U ∧ IsConnected (points U) ∧ U ≠ ⊤ ∧ Harmonic (points U) m

theorem laws_around (hk : flowing k) (hp : Dom U m) (hz : z ∈ points U) (c : ℝ) :
    ExitLaws (.flow k 0 0) (around U z) fun w => m (w + z) + c :=
  exitLaws_of N22_1Fin.n22_1_of (N27_3Fin.good_flow hk)
    (N30_2Around.properData_around c hp.1 hp.2.2.1 hp.2.1 hp.2.2.2 hz)

/-- What is used of one stopped past. -/
structure Past (U : Window) (z : ℂ) (n : ℕ) (T : PlaneRay → ℝ) (e : PlaneRay) : Prop where
  good : e ∈ Good
  geo : e.geometricTo (T e)
  sub : e.trace (T e) ⊆ closure (points (exhauster (around U z) n))
  cpt : insideCompactly (exhauster (around U z) n) (around U z)

namespace Past

variable {n : ℕ} {T : PlaneRay → ℝ} {e : PlaneRay}

theorem sub_V (H : Past U z n T e) : e.trace (T e) ⊆ points (around U z) := H.sub.trans H.cpt.2

theorem closed (H : Past U z n T e) : IsClosed (e.trace (T e)) :=
  (N24_3Fin.hull_trace H.geo le_rfl).comp.isClosed

theorem rgeo (H : Past U z n T e) : (rcdAt T e).2.geometricTo (rcdAt T e).1 := rcd_geo H.geo le_rfl

theorem rgood (H : Past U z n T e) : rcdAt T e ∈ N27_3K2.GoodR := N22_1Fin.good_absolute H.good _

theorem hul_closed (H : Past U z n T e) : IsClosed (hul z (rcdAt T e)) := N27_3K2.isClosed_hul H.rgeo

theorem hul_sub (H : Past U z n T e) : hul z (rcdAt T e) ⊆ points U := by
  rw [hul_rcd]
  rintro _ ⟨w, hw, rfl⟩
  exact mem_around.1 (H.sub_V hw)

end Past

/-- **Given the record of one ray.** -/
theorem one_ray [IsProbabilityMeasure P] (hk : flowing k) (hp : Dom U m)
    (hs : RaySample (.proper U m) (.flow k 0 0) P z θ h γ) (n : ℕ) {T : PlaneRay → ℝ}
    (hT : exitStop (exhauster (around U z) n)
      (P.map fun x => (γ x n, moveField (around U z) z (θ * chi k) (h x))) T) :
    AEMeasurable (fun x => rcdAt T (γ x n)) P ∧ (∀ᵐ x ∂P, Past U z n T (γ x n)) ∧
    ∃ M : Ω → Fld U,
      GreenGiven P (readSigma P fun x => rcdAt T (γ x n)) h M
        (fun x => points U \ hul z (rcdAt T (γ x n))) ∧
      ∀ᵐ x ∂P, ∃ g : ℂ → ℝ, Harmonic (points U \ hul z (rcdAt T (γ x n))) g ∧
        Represents (M x) (points U \ hul z (rcdAt T (γ x n))) g ∧
        ∀ t ∈ Ioo (-1 : ℝ) 1, Tendsto (fun u => g (N27_3Fin.bank z (rcdAt T (γ x n)) u) -
          ownMean k θ z (rcdAt T (γ x n)) (N27_3Fin.bank z (rcdAt T (γ x n)) u))
            (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := by
  have hE := laws_around hk hp hs.1 (θ * chi k)
  have hlaw := sample_law hp.2.2.1 hs
  set V := around U z with hVd
  set W := exhauster V n
  set Φ : Ω → ExitPair V := fun x => (γ x n, moveField V z (θ * chi k) (h x)) with hΦd
  set m' : ℂ → ℝ := fun w => m (w + z) + θ * chi k with hm'
  have h1 : HasLawOn P Φ (exitJoint (.flow k 0 0) m' W V) := by
    have h2 := hE.max.2.2 n
    have h3 := hlaw.2
    change P.map (fun x => (γ x, moveField V z (θ * chi k) (h x))) = maximal _ V m' at h3
    have h4 : AEMeasurable (fun x => (γ x, moveField V z (θ * chi k) (h x))) P := hlaw.1
    rw [← h3] at h2
    refine ⟨h2.1.comp_aemeasurable h4, ?_⟩
    rw [← h2.2, AEMeasurable.map_map_of_aemeasurable h2.1 h4]
    rfl
  set J := exitJoint (.flow k 0 0) m' W V
  have hW : exitWindow W V := (hE.ex.1 n).1
  have pres : ExitPrescription (.flow k 0 0) m' W J := hE.pres W hW
  rw [h1.2] at hT
  have hadm : ∀ᵐ x ∂P, Adm (.flow k 0 0) W (γ x n) := by
    have := N22_1Fin.ae_adm pres
    rw [← h1.2] at this
    exact ae_of_ae_map h1.1 this
  have hle : ∀ᵐ x ∂P, T (γ x n) ≤ (γ x n).exitTime W := by
    have := hT.2
    rw [← h1.2] at this
    exact ae_of_ae_map h1.1 this
  have hpast : ∀ᵐ x ∂P, Past U z n T (γ x n) := by
    filter_upwards [hadm, hle] with x a b
    exact ⟨a.good, a.geometricTo_le b, a.trace_subset hW.1 b, hW.2.2⟩
  have hrec : AEMeasurable (fun x : ExitPair V => rcdAt T x.1) J :=
    N22_1Fin.aemeasurable_record (N22_1Fin.ae_good pres) hT.1.1
  refine ⟨?_, hpast, ?_⟩
  · rw [← h1.2] at hrec
    exact hrec.comp_aemeasurable h1.1
  obtain ⟨N, hN, hG⟩ := pres.2.2 T hT
  have pull := green_pull (F := fun x : ExitPair V => rcdAt T x.1) h1.1 h1.2 hrec measurable_snd hG
  have back := green_back (z := z) (c := θ * chi k) (h := h) (K := fun x => (γ x n).trace (T (γ x n)))
    (hpast.mono fun x a => a.closed) pull
  refine ⟨fun x => moveField U (-z) (-(θ * chi k)) (N (Φ x)), ?_, ?_⟩
  · have : (fun x => points U \ hul z (rcdAt T (γ x n))) =
        fun x => points U \ (· + z) '' (γ x n).trace (T (γ x n)) := funext fun x => by rw [hul_rcd]
    rw [this]
    exact back
  have hN' : ∀ᵐ x ∂P, (γ x n).grounded (.flow k 0 0) m' (T (γ x n)) (N (Φ x)) := by
    rw [← h1.2] at hN
    exact ae_of_ae_map h1.1 hN
  filter_upwards [hpast, hN'] with x a b
  obtain ⟨g, g1, g2, g3⟩ := own_mean hE.data.1.2 hE.data.2.2.2.2 a.geo le_rfl a.sub_V b
  set K := (γ x n).trace (T (γ x n))
  have hh : hul z (rcdAt T (γ x n)) = (· + z) '' K := hul_rcd z T (γ x n)
  have hmv : ∀ w : ℂ, w ∈ points U \ hul z (rcdAt T (γ x n)) ↔ w - z ∈ points V \ K := by
    intro w
    rw [hh]
    have e1 : w - z ∈ points V ↔ w ∈ points U := by rw [mem_around, sub_add_cancel]
    have e2 : w ∈ (· + z) '' K ↔ w - z ∈ K :=
      ⟨fun ⟨a, ha, e⟩ => by rw [← e]; simpa using ha, fun h => ⟨_, h, sub_add_cancel w z⟩⟩
    rw [Set.mem_sdiff, Set.mem_sdiff, e1, e2]
  have hharm : Harmonic (points U \ hul z (rcdAt T (γ x n))) fun w => g (w - z) - θ * chi k := by
    intro w hw
    have h2 := g1 (w - z) ((hmv w).1 hw)
    have h3 : InnerProductSpace.HarmonicAt (fun w => g (w + -z)) w :=
      N30_2Around.harmonicAt_comp_add_const (by rwa [← sub_eq_add_neg])
    simp only [← sub_eq_add_neg] at h3
    exact h3.sub (InnerProductSpace.harmonicAt_const _)
  refine ⟨fun w => g (w - z) - θ * chi k, hharm, fun φ hφ => ?_, fun t ht => ?_⟩
  · rw [back_apply]
    have hs' : tsupport (bk (-z) maps_around φ : Test V) ⊆ points V \ K := by
      have e : ((bk (-z) maps_around φ : Test V) : ℂ → ℝ) = fun w => φ (w + z) := by
        funext w; rw [bk_apply, sub_neg_eq_add]
      rw [e, N25_1Fin.tsupport_mv]
      intro w hw
      have := (hmv _).1 (hφ hw)
      simpa using this
    rw [g2 _ hs']
    have i1 := N27_1Fin.integrable_harm (fun w hw => (g1 w hw).1.continuousAt.continuousWithinAt)
      (bk (-z) maps_around φ) hs'
    have e1 : ∫ w, g w * bk (-z) (maps_around (U := U) (z := z)) φ w = ∫ w, g (w - z) * φ w := by
      rw [← integral_sub_right_eq_self (fun w => g w * bk (-z) (maps_around (U := U) (z := z)) φ w) z]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      beta_reduce
      rw [bk_apply]; congr 2; ring
    have i2 : Integrable fun w => g (w - z) * φ w := by
      have := i1.comp_sub_right z
      refine this.congr (ae_of_all _ fun w => ?_)
      beta_reduce
      rw [bk_apply]; congr 2; ring
    have i3 : Integrable fun w => θ * chi k * φ w := (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    rw [e1, show mass φ = ∫ w, φ w from rfl]
    simp only [sub_mul]
    rw [integral_sub i2 i3, integral_const_mul]
    ring
  · refine (g3 t ht).congr fun u => ?_
    have e1 : N27_3Fin.bank 0 (T (γ x n), (γ x n).absolute (T (γ x n))) u =
      N27_3Fin.bank z (rcdAt T (γ x n)) u - z := (bank_zero z _ u).symm
    rw [e1]
    show _ = _ - (((γ x n).absolute (T (γ x n))).extMean (.flow k 0 0) (T (γ x n)) _ - θ * chi k)
    rw [rcd_extMean]; ring

end

end IGBlueprint.Lib.N27_3K1
