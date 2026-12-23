import IGBlueprint.Lib.N78_MvkPth
import IGBlueprint.Lib.N78_MvaRec
import IGBlueprint.Lib.N78_MstStp
import IGBlueprint.Lib.N79_1PosStaLin

/-!
# Node 78.1: `CutSidesStep`

`through_twice`: when the stopped line `X.through D` meets a set `C`, the line `X` stopped at `C` is `X.through D` stopped at `C`, so it is read from the
record. `stop_rec`: the boundary line stopped at a fixed closed set is a record with a density. `cutSidesStep_of`: `CutSidesStep` from `PathSidesStep`
and `FollowStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mvk

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco
open IGBlueprint.Lib.N78_Mct (SetRec setRec_trace)

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-- A line stopped twice. -/
theorem through_twice {X : Curve} {C D : Set Sph} (hC : IsClosed C) (h : ((X.through D).trace ∩ C).Nonempty) :
    (X.through D).through C = X.through C := by
  have hσ := N15_3G1Cut.firstTime_mem X D
  have hρ := N15_3G1Cut.firstTime_mem (X.through D) C
  set σ := X.firstTime D with eσ
  set ρ := (X.through D).firstTime C with eρ
  have hσρ : σ * ρ ∈ I := unitInterval.mul_mem hσ hρ
  have hit : X.run (σ * ρ) ∈ C := by
    rw [eσ, ← run_through X D hρ]
    rcases (N5_4Fin.firstTime_hit hC (X.through D)).2 with h1 | h1
    · exact h1
    · obtain ⟨_, ⟨u, hu, rfl⟩, h2⟩ := h
      have h3 : ρ ≤ u := time_le hu h2
      rwa [show ρ = u from le_antisymm h3 (hu.2.trans_eq h1.symm)]
  have e : X.firstTime C = σ * ρ := by
    refine le_antisymm (time_le hσρ hit) (not_lt.1 fun h1 => ?_)
    obtain ⟨h2, h3 | h3⟩ := N5_4Fin.firstTime_hit hC X
    · have h0 : 0 < σ := by
        rcases hσ.1.eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at h1; exact absurd h2.1 (not_le.2 h1)
        · exact h0
      have h4 : X.firstTime C / σ < ρ := (div_lt_iff₀ h0).2 (by rwa [mul_comm])
      have h5 : X.firstTime C / σ ∈ I := ⟨div_nonneg h2.1 h0.le, h4.le.trans hρ.2⟩
      refine absurd (time_le (Z := X.through D) h5 ?_) (not_le.2 h4)
      rw [run_through X D h5, ← eσ, mul_div_cancel₀ _ h0.ne']
      exact h3
    · exact absurd (h3 ▸ h1) (not_lt.2 hσρ.2)
  show (X.part 0 σ).part 0 ρ = X.part 0 (X.firstTime C)
  rw [e, N1_1.part_part X hσ hρ]

theorem through_simple {X : Curve} (hX : X.Simple) {D : Set Sph} (h0 : 0 < X.firstTime D) : (X.through D).Simple := by
  intro u hu v hv e
  have hσ := N15_3G1Cut.firstTime_mem X D
  rw [run_through X D hu, run_through X D hv] at e
  exact mul_left_cancel₀ h0.ne' (hX (unitInterval.mul_mem hσ hu) (unitInterval.mul_mem hσ hv) e)

/-- Nothing runs along a point of the wall. -/
theorem path_const {q : ℝ} {T : Set ℂ} {g : ℂ → ℝ} {Z : Curve} (h : ∀ u ∈ I, Z.run u ∉ half) : PathSides q T g Z := by
  have no : ∀ {φ : ℂ → ℂ} {τ : ℝ → ℝ} {s t : ℝ}, s < t → ¬OnLine φ Z τ s t := fun {φ τ s t} hst hon => by
    obtain ⟨r, hr⟩ := nonempty_Ioo.2 hst
    obtain ⟨h1, h2, h3⟩ := hon.2 r hr
    exact h _ h2 ⟨φ r, h1, h3⟩
  have nf : ∀ {φ : ℂ → ℂ} {s t : ℝ}, s < t → ¬RunsFwd φ Z s t := fun hst ⟨_, h1, _⟩ => no hst h1
  have nb : ∀ {φ : ℂ → ℂ} {s t : ℝ}, s < t → ¬RunsBwd φ Z s t := fun hst ⟨_, h1, _⟩ => no hst h1
  refine ⟨fun z₀ _ φ _ _ _ a _ s t hst _ τ hτ hτc => absurd ⟨hτc, hτ⟩ (no (φ := φ) hst), ?_, fun y _ => ⟨?_, ?_⟩⟩
  · exact fun φ a _ s x0 t h1 h2 _ _ n => ⟨fun _ hr => absurd hr (nf h2), fun hr => absurd hr (nb h1)⟩
  · exact fun φ a _ s x0 t h1 h2 _ _ n => ⟨fun _ hr => absurd hr (nb h2), fun hr => absurd hr (nf h1)⟩
  · exact fun φ a _ s x0 t h1 h2 _ _ => ⟨fun hr => absurd hr (nf h1), fun hr => absurd hr (nb h1)⟩

theorem thr_meas {C : Set Sph} (hC : IsClosed C) : Measurable fun c : Curve => c.through C :=
  CurveMeas.measurable_part.comp (measurable_id.prodMk (measurable_const.prodMk (N37_3.measurable_firstTime hC)))

/-- The boundary line stopped at a fixed closed set is a record with a density. -/
theorem stop_rec {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ready) {C : Set Sph} (hC : IsClosed C) :
    ∃ g : Curve → ℂ → ℝ, Rec (w.field q) (fun h => (graphPath q w h).through C) Curve.finiteTrace g := by
  have hG : FieldGraph q w (graphPath q w) := N47_3Fin.graph_spec hq.1 hw.1
  obtain ⟨g, hg, -⟩ := rec_of_loc (w := w) (q := q) (S := Curve.trace) (L := fun h => (graphPath q w h).through C) ((thr_meas hC).comp hG.1)
    setRec_trace ⟨_, N78_Mst.stop_loc hq.1 hq.2 hw hG hC⟩ (by
      filter_upwards [N78_Mse.graph_thin hq.1 hq.2 hw hG, N79_1PosSta.ae_graph hq hw] with h a b
      refine ⟨N78_Mse.ThinIn.mono (preimage_mono (N78_Mct.trace_through _ _)) a, N78_Mse.attached_curve ?_⟩
      show ((graphPath q w h).through C).start ∉ half
      rw [N78_Mct.start_through, b.2.1]
      exact N78_Mse.zero_not_half)
  exact ⟨g, hg⟩

/-- **`CutSidesStep`** from `PathSidesStep` and `FollowStep`. -/
theorem cutSidesStep_of (hPath : PathSidesStep) (hF : FollowStep) : CutSidesStep := by
  intro q w hq hw K _ F S D hFm hD g R
  have hchi : chi q ≠ 0 := (N27_5Fin.chi_pos hq).ne'
  choose g₀ R₀ using fun i => stop_rec hq hw (fam_closed i)
  have h1 : ∀ i, ∀ᵐ h ∂w.field q, PathSides q ((graphPath q w h).through (fam i)).finiteTrace (g₀ i ((graphPath q w h).through (fam i)))
      ((graphPath q w h).through (fam i)) := fun i => hPath q w hq hw _ (fam_closed i) (g₀ i) (R₀ i)
  have h2 := fun i => hF q w hq _ _ (fun h => (F h, (graphPath q w h).through (D (F h)))) (fun h => (graphPath q w h).through (fam i))
    (fun k : K × Curve => S k.1 ∪ k.2.finiteTrace) Curve.finiteTrace g (g₀ i) {k : K × Curve | (k.2.trace ∩ fam i).Nonempty}
    (fun k => k.2.through (fam i)) (measurable_snd (setRec_trace.2 _ (fam_closed i))) ((thr_meas (fam_closed i)).comp measurable_snd) R (R₀ i)
    (ae_of_all _ fun h hh => by
      have e := through_twice (X := graphPath q w h) (D := D (F h)) (fam_closed i) hh
      refine ⟨e.symm, fun x hx => .inr ?_⟩
      have hx' : pt x ∈ ((graphPath q w h).through (fam i)).trace := hx
      rw [← e] at hx'
      exact N78_Mct.trace_through _ _ hx')
  have : Countable (TopologicalSpace.countableBasis Sph × Bool) := by
    have := (TopologicalSpace.countable_countableBasis Sph).to_subtype
    infer_instance
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, N79_1PosSta.ae_graph hq hw] with h a b c
  rcases (N15_3G1Cut.firstTime_mem (graphPath q w h) (D (F h))).1.eq_or_lt with h0 | h0
  · refine path_const fun u hu => ?_
    rw [run_through _ _ hu, ← h0, zero_mul, show (graphPath q w h).run 0 = pt 0 from c.2.1]
    exact N78_Mse.zero_not_half
  · refine path_of_cuts hchi (through_simple c.1 h0) fun i hi => ?_
    have e := through_twice (X := graphPath q w h) (D := D (F h)) (fam_closed i) hi
    rw [e]
    exact (b i hi).path hchi subset_rfl (a i)

end IGBlueprint.Lib.N78_Mvk
