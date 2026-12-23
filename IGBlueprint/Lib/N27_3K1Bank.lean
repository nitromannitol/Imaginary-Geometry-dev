import IGBlueprint.Lib.N27_3K1Ker
import IGBlueprint.Lib.N30_2FinBank
import IGBlueprint.Lib.N26_2L
import IGBlueprint.Lib.N27_1FinPot
import IGBlueprint.S25Bank

/-!
# Node 27.3, piece K1: the two means at the tip of one ray

`bank_odd`: by the sealed node 25.5 the difference between the mean given both pasts and the mean given one past
extends oddly across the prime end of the tip, whenever the chart at the tip avoids the other past.
`exists_radius`: this holds for a small chart if the tip is not a limit of the rest of the other past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3K1

open IGBlueprint IGBlueprint.Lib.N27_3Fin LQGMetric
open IGBlueprint.Lib.N30_2Rec (Entry)

theorem bankChart_of {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {f : ℂ → ℂ} (hf : EqOn f (N27_3Fin.bank z r) IGBlueprint.H) {A : Set ℂ} (hA : Disjoint A (hul z r))
    (hm : MapsTo (N27_3Fin.bank z r) (halfDisk δ) A) : bankChart A δ f := by
  have h := N27_3K2.bkChart_bank hg hA hδ hm
  rw [min_eq_left hδ1] at h
  have e0 : IGBlueprint.H ∩ ball ((0 : ℝ) : ℂ) δ = halfDisk δ := by rw [Complex.ofReal_zero]; rfl
  have hs : halfDisk δ ⊆ IGBlueprint.H := inter_subset_left
  refine ⟨hδ, ?_, ?_, ?_, fun t ht L hL hLc => ?_⟩
  · have := h.diff
    rw [e0] at this
    exact this.congr fun w hw => hf (hs hw)
  · have := h.inj
    rw [e0] at this
    exact fun a ha b hb hab => this ha hb (by rw [← hf (hs ha), ← hf (hs hb)]; exact hab)
  · exact fun w hw => by rw [hf (hs hw)]; exact hm hw
  · have h1 := h.proper t (by
      rw [Complex.ofReal_zero, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.2 ht) L hL hLc
    filter_upwards [h1.filter_mono (nhdsWithin_mono _ hs), self_mem_nhdsWithin] with w a b
    rw [hf (hs b)]; exact a

theorem bank_cont {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) :
    ContinuousOn (N27_3Fin.bank z r) IGBlueprint.H := by
  have hH := N24_3Fin.hull_trace hg le_rfl
  have h1 : DifferentiableOn ℂ (fun u : ℂ => N24_3Fin.E (u - (r.2.U r.1 : ℂ))) IGBlueprint.H :=
    (N24_3Fin.E_diff.comp (differentiable_id.sub_const _)).differentiableOn
  exact ((hH.F_diff.comp h1 fun u hu => N27_3K2.E_punc hu _).add_const z).continuousOn

theorem bank_off {z : ℂ} {r : Rcd} (hg : r.2.geometricTo r.1) {u : ℂ} (hu : u ∈ IGBlueprint.H) :
    N27_3Fin.bank z r u ∉ hul z r := by
  rintro ⟨w, hw, e⟩
  have h1 := N24_3Fin.Hull.ext_disjoint (bank_ext (z := z) hg hu)
  rw [← e] at h1
  exact h1 (by simpa using hw)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A Green law with a known harmonic mean splits. -/
theorem split_of_green {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} {m : ℂ → ℝ} (hG : G ≤ mΩ) {h M : Ω → Fld U} (hh : AEMeasurable h P)
    {A : Ω → Window} (hA : Recorded P G A) (hd : ∀ᵐ x ∂P, HarmonicDist (M x) (points (A x)))
    (hg : GreenGiven P G h M (points ∘ A)) : SplitMean (.proper U m) P G h A M := by
  obtain ⟨M', hM', he⟩ := N30_2RecordedMean.exists_measurable_of_recorded (M := M) (G := G) ⟨hg.1, hg.2.1⟩
  have h1 := green_shift hG hh hM' he hM' he hg
  have e1 : (fun x => M x - M x) = fun _ => 0 := funext fun x => sub_self _
  rw [e1] at h1
  exact ⟨hA, hg.1, ⟨hg.1, hg.2.1⟩, hd, h1⟩

section

variable {U : Window} {m : ℂ → ℝ} {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}
  {k : ℝ} {n : ℕ} {T : Fin 2 → PlaneRay → ℝ}

/-- The part of the window off one past. -/
def oneR (U : Window) (z : ℂ) (r : Rcd) : Window := restR U (fun _ => z) fun _ => r

theorem oneR_eq {z : ℂ} {T : PlaneRay → ℝ} {e : PlaneRay} (H : Past U z n T e) :
    points (oneR U z (rcdAt T e)) = points U \ hul z (rcdAt T e) := by
  unfold oneR
  rw [points_restR, union_self, N27_3K2.closure_arc H.rgood H.rgeo]

namespace Two

variable (S : Two P k U m z θ h γ n T)
include S

theorem meas_rec (i : Fin 2) : AEMeasurable (fun x => rcdAt (T i) (γ x i n)) P :=
  (measurable_pi_apply i).comp_aemeasurable S.meas_recs

/-- **The field given one stopped ray.** -/
theorem one_split (i : Fin 2) : ∃ M₁ : Ω → Fld U,
    SplitMean (.proper U m) P (readSigma P fun x => rcdAt (T i) (γ x i n)) h
      (fun x => oneR U (z i) (rcdAt (T i) (γ x i n))) M₁ ∧
    ∀ᵐ x ∂P, ∃ g : ℂ → ℝ, Harmonic (points U \ hul (z i) (rcdAt (T i) (γ x i n))) g ∧
      Represents (M₁ x) (points U \ hul (z i) (rcdAt (T i) (γ x i n))) g ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, Tendsto (fun u => g (N27_3Fin.bank (z i) (rcdAt (T i) (γ x i n)) u) -
        ownMean k (θ i) (z i) (rcdAt (T i) (γ x i n)) (N27_3Fin.bank (z i) (rcdAt (T i) (γ x i n)) u))
          (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := by
  have := S.prob
  obtain ⟨hR, hp, M₁, h1, h2⟩ := one_ray S.fam.1 S.data (S.fam.2.2.2.2.1 i) n (S.stop i)
  refine ⟨M₁, split_of_green (N42_1Fin.readSigma_le _) S.meas_h ?_ ?_ ?_, h2⟩
  · have hm : Measurable (oneR U (z i)) :=
      (meas_restR U fun _ => z i).comp (measurable_pi_iff.2 fun _ => measurable_id)
    refine ⟨hm.comp_aemeasurable hR, fun B hB => ?_⟩
    refine ⟨(fun x => oneR U (z i) (hR.mk _ x)) ⁻¹' B, (hm.comp (N30_2Ker.measurable_mk_readSigma hR)) hB, ?_⟩
    filter_upwards [hR.ae_eq_mk] with x hx
    rw [mem_preimage, mem_preimage, ← hx]
  · filter_upwards [hp, h2] with x a b
    obtain ⟨g, g1, g2, -⟩ := b
    rw [oneR_eq a]
    exact ⟨g, g1, g2⟩
  · refine ⟨h1.1, h1.2.1, fun φ => (h1.2.2 φ).trans ?_⟩
    filter_upwards [hp] with x a
    show _ = charGaussian _ (greenCov (points (oneR U (z i) _)) φ φ)
    rw [oneR_eq a]

/-- **The two means at the tip of one ray.** -/
theorem bank_odd (i : Fin 2) {M M₁ : Ω → Fld U}
    (hM : SplitMean (.proper U m) P
      (readSigma P fun x => (List.ofFn (ent (fun i => T i (γ x i n)) (γ x)), M x)) h
      (fun x => rest U z fun i => rcdAt (T i) (γ x i n)) M)
    (hM₁ : SplitMean (.proper U m) P (readSigma P fun x => rcdAt (T i) (γ x i n)) h
      (fun x => oneR U (z i) (rcdAt (T i) (γ x i n))) M₁)
    {C : Set ℂ} (hC : IsClosed C) (hCU : C ⊆ points U) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᵐ x ∂P, MapsTo (N27_3Fin.bank (z i) (rcdAt (T i) (γ x i n))) (halfDisk δ)
        (C ∩ points (rest U z fun i => rcdAt (T i) (γ x i n))) →
      ∀ u ∈ Ioo 0 δ, oddAcross u
        (hvalue (M x - M₁ x) ∘ N27_3Fin.bank (z i) (rcdAt (T i) (γ x i n))) := by
  have := S.prob
  have hR := S.meas_rec i
  set R : Ω → Rcd := fun x => rcdAt (T i) (γ x i n) with hRd
  have hb : ∀ w : ℂ, ∃ b : Rcd → ℂ, Measurable b ∧ (w ∈ IGBlueprint.H →
      ∀ r ∈ N27_3K2.GoodR, r.2.geometricTo r.1 → b r = N27_3Fin.bank (z i) r w) := fun w => by
    by_cases hw : w ∈ IGBlueprint.H
    · obtain ⟨b, h1, h2⟩ := N27_3K2.exists_bank (z i) hw
      exact ⟨b, h1, fun _ => h2⟩
    · exact ⟨fun _ => 0, measurable_const, fun h => absurd h hw⟩
  choose b hbm hbe using hb
  have hRm := N30_2Ker.measurable_mk_readSigma hR
  set f : Ω → ℂ → ℂ := fun x w => b w (hR.mk R x) with hfd
  have hfm : ∀ w, Measurable[readSigma P R] fun x => f x w := fun w => (hbm w).comp hRm
  have hfe : ∀ᵐ x ∂P, EqOn (f x) (N27_3Fin.bank (z i) (R x)) IGBlueprint.H := by
    filter_upwards [hR.ae_eq_mk, S.pasts] with x h1 h2 w hw
    show b w (hR.mk R x) = _
    rw [← h1]
    exact hbe w hw _ (h2 i).rgood (h2 i).rgeo
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (halfDisk δ)
  have hEm : MeasurableSet[readSigma P R] {x | ∀ w ∈ D, f x w ∈ C} := by
    have e : {x | ∀ w ∈ D, f x w ∈ C} = ⋂ w ∈ D, (fun x => f x w) ⁻¹' C := by ext x; simp
    rw [e]
    exact MeasurableSet.biInter hD fun w _ => hfm w hC.measurableSet
  have hin : halfDisk δ ⊆ IGBlueprint.H := inter_subset_left
  have hchart : ∀ᵐ x ∂P, x ∈ {x | ∀ w ∈ D, f x w ∈ C} → bankChart (points (oneR U (z i) (R x))) δ (f x) := by
    filter_upwards [hfe, S.pasts] with x h1 h2 hx
    have hm : MapsTo (N27_3Fin.bank (z i) (R x)) (halfDisk δ) C :=
      N30_2Fin.mapsTo_of_dense ((bank_cont (h2 i).rgeo).mono hin) hC hDd fun w hw => by
        rw [← h1 (hin w.2)]; exact hx w hw
    rw [oneR_eq (h2 i)]
    exact bankChart_of (h2 i).rgeo hδ hδ1 h1 disjoint_sdiff_left
      fun w hw => ⟨hCU (hm hw), bank_off (h2 i).rgeo (hin hw)⟩
  have key := N30_2Fin.one_chart IGBlueprint.n25_5 (sigma_le_one (P := P) (T := T) (γ := γ) (n := n) (M := M) i)
    (N42_1Fin.readSigma_le _) S.meas_h (b := .proper U m) (A := fun x => oneR U (z i) (R x)) ?_ hM₁ hM hfm hEm hchart
  · filter_upwards [key, hfe] with x h1 h2 hm u hu
    have h3 := h1 (fun w _ => by rw [h2 (hin w.2)]; exact (hm w.2).1)
      (fun w hw => by rw [h2 (hin hw)]; exact (hm hw).2) u hu
    obtain ⟨v, v1, v2, v3⟩ := h3
    refine ⟨v, v1, fun w hw => ?_, v3⟩
    rw [v2 hw, Function.comp_apply, Function.comp_apply, h2 hw.1]; rfl
  · filter_upwards [S.pasts] with x h2
    refine ⟨?_, fun w hw => (interior_subset hw).1⟩
    show points (rest U z _) ⊆ points (oneR U (z i) _)
    rw [oneR_eq (h2 i)]
    intro w hw
    have h3 := interior_subset hw
    refine ⟨h3.1, fun h4 => h3.2 ?_⟩
    fin_cases i
    · exact .inl h4
    · exact .inr h4

end Two

end

end IGBlueprint.Lib.N27_3K1
