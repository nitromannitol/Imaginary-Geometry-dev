import IGBlueprint.Lib.N27_4_ClockCover
import IGBlueprint.Lib.N27_4_ClockNull
import IGBlueprint.Lib.N27_4_HeldFiber
import IGBlueprint.Lib.N27_4_PrefixUnique
import IGBlueprint.Lib.N27_4_SlotDefs

/-! No return on one side of the reference pair (Node 27.4, card 108). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem no_return_side {k d : ℝ} (hk : flowing k) (hd : 0 < d) (e : Side)
    {A B : HField → Stage} (hB : Measurable B)
    (hal : ∀ᵐ x ∂(refWordL k d).field k,
      (A x).path = heldCurve k d e x ∧ (B x).path = incCurve k d e x)
    {E : Set HField} (hE : MeasurableSet E) {f : HField → ℂ → ℂ}
    (hm : ∀ z ∈ H, Measurable (E.indicator fun h => f h z))
    (hg : ∀ᵐ x ∂((refWordL k d).field k).restrict E,
      InnerStage (A x) ∧ InnerStage (B x) ∧ ContinuousOn (f x) H)
    (sA sB : ℝ≥0)
    (hdeter : ∀ x ∈ E, ∀ y ∈ E, (A x).track sA = (A y).track sA →
      (B x).track sB = (B y).track sB → EqOn (f x) (f y) H)
    {K : ℕ → Set ℂ} (hK : ∀ n, IsClosed (K n)) :
    ∀ᵐ x ∂((refWordL k d).field k).restrict E, ∀ n, ∀ θ u : ℝ, u ∈ Ioo (0 : ℝ) 1 →
      (A x).path.run u ∈ (B x).path.trace → value ((A x).path.run u) ∉ (B x).track sB →
      ¬ (boundaryPassage k θ (A x).path).returning u (f x '' (K n ∩ H)) := by
  obtain ⟨_, hG₀, -⟩ := held_conditional hk hd e
  have ma : AEMeasurable (heldCurve k d e) ((refWordL k d).field k) := hG₀.1
  have mb : AEMeasurable (incCurve k d e) ((refWordL k d).field k) :=
    measurable_fst.comp_aemeasurable hG₀.2.1
  obtain ⟨a, am, ae⟩ : ∃ a : HField → Curve, Measurable a ∧
      heldCurve k d e =ᵐ[(refWordL k d).field k] a := ⟨_, ma.measurable_mk, ma.ae_eq_mk⟩
  obtain ⟨b, bm, be⟩ : ∃ b : HField → Curve, Measurable b ∧
      incCurve k d e =ᵐ[(refWordL k d).field k] b := ⟨_, mb.measurable_mk, mb.ae_eq_mk⟩
  have hgood : ∀ᵐ x ∂(refWordL k d).field k, x ∈ E →
      (InnerStage (A x) ∧ InnerStage (B x) ∧ ContinuousOn (f x) H) ∧
        (A x).path = a x ∧ (B x).path = b x := by
    filter_upwards [(ae_restrict_iff' hE).1 hg, hal, ae, be] with x h1 h2 h3 h4 hx
    exact ⟨h1 hx, h2.1.trans h3, h2.2.trans h4⟩
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hGm : MeasurableSet (E \ N) := hE.diff hNm
  have hGood : ∀ x ∈ E \ N, (InnerStage (A x) ∧ InnerStage (B x) ∧ ContinuousOn (f x) H) ∧
      (A x).path = a x ∧ (B x).path = b x := fun x hx => by
    by_contra hcon
    exact hx.2 (hsub fun h => hcon (h hx.1))
  have hGE : ∀ᵐ x ∂((refWordL k d).field k).restrict E, x ∈ E \ N := by
    refine (ae_restrict_iff' hE).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx hxE
    exact ⟨hxE, hx⟩
  have hind : ∀ z ∈ H, Measurable ((E \ N).indicator fun h => f h z) := fun z hz => by
    have e1 : ((E \ N).indicator fun h => f h z) =
        (E \ N).indicator (E.indicator fun h => f h z) := by
      rw [indicator_indicator, inter_eq_left.2 diff_subset]
    rw [e1]
    exact (hm z hz).indicator hGm
  obtain ⟨T, t1, t2, t3⟩ :=
    clocks_cover_returns hGm am hind (fun x hx => (hGood x hx).1.2.2) hK
  have hpath : ∀ x ∈ E \ N, (a x).Simple ∧ halfChord (a x) ∧ MapsTo (a x).run (Ioo 0 1) half ∧
      InnerStage (B x) ∧ (B x).path = b x := fun x hx => by
    obtain ⟨⟨h1, h2, -⟩, h3, h4⟩ := hGood x hx
    rw [← h3]
    exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h2, h4⟩
  have hdet : ∀ x ∈ E \ N, ∀ y ∈ E \ N, a x = a y →
      (A x).track sA = (A y).track sA := fun x hx y hy hab => by
    obtain ⟨⟨i, -, -⟩, p, -⟩ := hGood x hx
    obtain ⟨⟨j, -, -⟩, q, -⟩ := hGood y hy
    exact (track_eq_of_path_eq sA i.1 i.2.1 i.2.2.1 i.2.2.2.1 j.1 j.2.1 j.2.2.1 j.2.2.2.1
      i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2 (p.trans (hab.trans q.symm))).1
  have hno : ∀ i, ∀ᵐ x ∂(refWordL k d).field k, x ∉ lateContact (E \ N) a b B sB (T i) := fun i =>
    no_late_clock hk hd e hGm am bm hB hpath sB (t1 i)
      (fun x hx y hy hab ht => t2 i x hx y hy hab
        (hdeter x hx.1 y hy.1 (hdet x hx y hy hab) ht))
      ((ae.and be).mono fun x hx => ⟨hx.1.symm, hx.2.symm⟩)
  filter_upwards [hGE, ae_restrict_of_ae (ae_all_iff.2 hno)] with x hx hT n θ u hu h1 h2 hret
  obtain ⟨-, p1, p2⟩ := hGood x hx
  rw [p1] at h1 h2 hret
  rw [p2] at h1
  obtain ⟨i, hi⟩ := t3 x hx (hpath x hx).1 (hpath x hx).2.1 n k θ u hu hret
  refine hT i ⟨hx, ?_, ?_, ?_⟩
  · rw [hi]
    exact hu
  · rw [hi]
    exact h1
  · rw [hi]
    exact h2

end IGBlueprint.Lib.N27_4
