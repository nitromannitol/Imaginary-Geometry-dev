import IGBlueprint.Lib.N77_5FinPrdSlwStp
import IGBlueprint.Lib.N77_3FinTie

/-!
# 77.5, `SecondLaw`: the null events of the middle piece between two tips which are known only on an event (`stops`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_3Fin IGBlueprint.Lib.N77_3Fin.Sup
open IGBlueprint.Lib.N10_6 (antichainStop chainCut_eq reach Antichain)
open IGBlueprint.Lib.StrongMarkov (prefix_trans)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {φ ψ : Curve → Curve}

/-- **The middle piece between two tips known on `E`.** -/
theorem stops {q l r : ℝ} (hq : q ∈ Ioo 0 4) (hl : -2 < l) (hr : -2 < r) {E : Set Curve} (hE : MeasurableSet E)
    (hφ : Measurable φ) (hψ : Measurable ψ) (h1 : ∀ X ∈ E, Pcs φ ψ X)
    (h2 : ∀ X ∈ E, ∀ X' ∈ E, (φ X).Prefix X' → φ X' = φ X) (h3 : ∀ X ∈ E, ∀ X' ∈ E, (ψ X).Prefix X'.rev → ψ X' = ψ X)
    (h4 : ∀ᵐ X ∂chordal q (.adjacent l r), ∀ X₀ ∈ E, ∀ X₁ ∈ E, ∀ a b, 0 < a → a < b → b < 1 → φ X₀ = X.part 0 a →
      ψ X₁ = (X.part b 1).rev → X ∈ E)
    {N : Set (Curve × Curve)} (hN : MeasurableSet N)
    (h5 : ∀ X ∈ E, ∀ X' ∈ E, φ X = φ X' → ψ X = ψ X' → ∀ m, (X, m) ∈ N → (X', m) ∈ N) :
    (∀ᵐ X ∂chordal q (.adjacent l r), X ∈ E → ∃ g, Dom (φ X, ψ X) g) ∧
      ((∀ᵐ X ∂chordal q (.adjacent l r), X ∈ E → (md φ ψ X).openTrace ⊆ half → (X, md φ ψ X) ∈ N) ↔
        ∀ᵐ X ∂chordal q (.adjacent l r), X ∈ E → ∀ g, Dom (φ X, ψ X) g → ∀ᵐ m ∂chordal q .bare, (X, m.map g) ∈ N) := by
  have hk4 : flowing q := hq
  have hk : ordinary q := ⟨hq.1, hq.2.le⟩
  have hw : (Word.adjacent l r).legal := N7_1.legal_adj hl hr
  have hP : IsProbabilityMeasure (chordal q (.adjacent l r)) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  set μ := chordal q (.adjacent l r) with hμ
  have hgood : ∀ᵐ X ∂μ, N5_3Fin.Good X := N5_3Fin.legal_good hk hw
  have : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨K, hK, cK⟩ := cover (μ := μ) hE hφ
  obtain ⟨L, hL, cL⟩ := cover (μ := μ) hE hψ
  obtain ⟨h, hh, hs⟩ := factor (μ := μ) hE (hφ.prodMk hψ)
  have aK : ∀ n, Antichain (K n) := by
    intro n c hc d hd hcd
    obtain ⟨X, m, rfl⟩ := (hK n).2 hc
    obtain ⟨X', m', rfl⟩ := (hK n).2 hd
    obtain ⟨-, a, b, ha, hab, hb, e, -⟩ := h1 X' m'
    exact (h2 X m X' m' (prefix_trans hcd ⟨a, ⟨ha.le, (hab.trans hb).le⟩, e.symm⟩)).symm
  have aL : ∀ n, Antichain (L n) := by
    intro n c hc d hd hcd
    obtain ⟨X, m, rfl⟩ := (hL n).2 hc
    obtain ⟨X', m', rfl⟩ := (hL n).2 hd
    obtain ⟨-, a, b, ha, hab, hb, -, e, -⟩ := h1 X' m'
    have h6 := tail_prefix X' (a := 0) (ha.trans hab).le hb.le zero_lt_one
    rw [N1_1.part_zero_one, ← e] at h6
    exact (h3 X m X' m' (prefix_trans hcd h6)).symm
  have fK : ∀ n, ∀ c ∈ K n, c.finish ∈ half := by
    intro n c hc
    obtain ⟨X, m, rfl⟩ := (hK n).2 hc
    exact (h1 X m).tips.tip
  let S := fun n => antichainStop (K n)
  let T := fun n => antichainStop (L n)
  have rd := fun n m X (hX : X ∈ E) => read (hK n).1 (hL m).1 (aK n) (aL m) (fK n) (h1 X hX)
  have bk : ∀ n m, ∀ᵐ X ∂μ, X ∈ (S n).live → (S n |>.cut X).finish ∈ half ∧ Ev (T m) ((S n).cut X) ((S n).tail X) →
      X ∈ E ∧ φ X ∈ K n ∧ ψ X ∈ L m := by
    intro n m
    filter_upwards [hgood, h4] with X a1 a2 a3 a4
    exact back (hK n).1 (hL m).1 (aK n) (aL m) (fK n) (hK n).2 (hL m).2 h2 h3 a1 a2 a3 a4.1 a4.2
  have tieAt := fun n m => tie hk4 hw (fun b hb hbh => adj_one hb hbh) (N10_6.antichainStop_valid (hK n).1 (aK n))
    (N10_6.antichainStop_valid (hL m).1 (aL m)) (zero_off (fK n))
  choose G hG hch htie using tieAt
  set N' : Set ((Curve × Curve) × Curve) := {z | (h z.1, z.2) ∈ N} with hN'
  have hN'm : MeasurableSet N' := ((hh.comp measurable_fst).prodMk measurable_snd) hN
  have eN : ∀ X ∈ E, h (φ X, ψ X) ∈ E ∧ (φ (h (φ X, ψ X)), ψ (h (φ X, ψ X))) = (φ X, ψ X) → ∀ m, ((φ X, ψ X), m) ∈ N' ↔ (X, m) ∈ N := by
    intro X hX hf m
    have e1 : φ (h (φ X, ψ X)) = φ X := congrArg Prod.fst hf.2
    have e2 : ψ (h (φ X, ψ X)) = ψ X := congrArg Prod.snd hf.2
    exact ⟨h5 _ hf.1 X hX e1 e2 m, h5 X hX _ hf.1 e1.symm e2.symm m⟩
  have hcha : ∀ᵐ X ∂μ, ∀ n m, X ∈ E → φ X ∈ K n → ψ X ∈ L m → ((φ X, ψ X), G n m (φ X, ψ X)) ∈ Charts := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    filter_upwards [hch n m] with X a1 hX b1 b2
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := rd n m X hX b1 b2
    have := a1 c1 ⟨c4, c5⟩
    rwa [c3, c2] at this
  refine ⟨?_, fun H => ?_, fun H => ?_⟩
  · filter_upwards [hcha, cK, cL] with X a1 a2 a3 hX
    obtain ⟨n, hn⟩ := a2 hX
    obtain ⟨m, hm⟩ := a3 hX
    exact ⟨_, charts_dom (a1 n m hX hn hm)⟩
  · have key : ∀ᵐ X ∂μ, ∀ n m, X ∈ E → φ X ∈ K n → ψ X ∈ L m →
        ∀ᵐ c ∂chordal q .bare, ((φ X, ψ X), c.map (ext (G n m (φ X, ψ X)))) ∈ N' := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
      have h6 := (htie n m N' hN'm).1 (by
        filter_upwards [H, bk n m, hs] with X a1 a2 a3 b1 b2 b3
        obtain ⟨d1, d2, d3⟩ := a2 b1 b2
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := rd n m X d1 d2 d3
        rw [c3, c2]
        rw [c6] at b3 ⊢
        exact (eN X d1 (a3 d1) _).2 (a1 d1 b3))
      filter_upwards [h6] with X a1 hX b1 b2
      obtain ⟨c1, c2, c3, c4, c5, -⟩ := rd n m X hX b1 b2
      have := a1 c1 ⟨c4, c5⟩
      rwa [c3, c2] at this
    filter_upwards [key, hcha, cK, cL, hs] with X a1 a2 a3 a4 a5 hX g hg
    obtain ⟨n, hn⟩ := a3 hX
    obtain ⟨m, hm⟩ := a4 hX
    refine (Dom.ae hk.1 (h1 X hX).tips (charts_dom (a2 n m hX hn hm)) hg (N := {c | (X, c) ∈ N}) (measurable_prodMk_left hN)).1 ?_
    exact (a1 n m hX hn hm).mono fun c hc => (eN X hX (a5 hX) _).1 hc
  · have key : ∀ᵐ X ∂μ, ∀ n m, X ∈ E → φ X ∈ K n → ψ X ∈ L m → (md φ ψ X).openTrace ⊆ half → ((φ X, ψ X), md φ ψ X) ∈ N' := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
      have h6 := (htie n m N' hN'm).2 (by
        filter_upwards [H, bk n m, hs, hcha] with X a1 a2 a3 a4 b1 b2
        obtain ⟨d1, d2, d3⟩ := a2 b1 b2
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := rd n m X d1 d2 d3
        rw [c3, c2]
        exact (a1 d1 _ (charts_dom (a4 n m d1 d2 d3))).mono fun c hc => (eN X d1 (a3 d1) _).2 hc)
      filter_upwards [h6] with X a1 hX b1 b2 b3
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := rd n m X hX b1 b2
      have := a1 c1 ⟨c4, c5⟩ (c6 ▸ b3)
      rwa [c3, c2, c6] at this
    filter_upwards [key, cK, cL, hs] with X a1 a3 a4 a5 hX b
    obtain ⟨n, hn⟩ := a3 hX
    obtain ⟨m, hm⟩ := a4 hX
    exact (eN X hX (a5 hX) _).1 (a1 n m hX hn hm b)

end IGBlueprint.Lib.N77_5FinPrd
