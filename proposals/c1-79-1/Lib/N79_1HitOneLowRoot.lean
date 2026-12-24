import IGBlueprint.Lib.N79_1HitLowRoot
import IGBlueprint.Lib.N79_1HitOneRoot

/-! # Node 79.1: `OneCutLow` from four statements (igx-s4)

`OneCutLow` has two clauses. Clause 2 (line 2, contacts from above) is `OneRoot.oneCut` in a mirror: the statements on
the lines are proved there, and only the plane geometry has to be read with the contacts on the other side. Clause 1
(line 1, at the height `tp - 2π`) is the same geometry at the height `tp - 2π`, followed by one turn of the strip, which
carries the line of angle `0` to the line of angle `r/χ`.

Stated: `LowGeom` (plane geometry, no field), `LowTurn` (one turn), `LowLine` (one line of angle `0` from a real root in
a real half disc), `LowMerge` (two such lines). Root: `oneCutLow_of_parts`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Lib.N79_1Edge (halfD rot)
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/-- The half disc at the height `c` of the left edge, as a set of the strip. -/
def stripD (c ε : ℝ) : Set Sph := pt '' {z : ℂ | 0 ≤ z.re ∧ ‖z - (c:ℂ)*Complex.I‖ < ε}

/-- **Stated lemma 1** (plane geometry). `A` runs along `F0` around the time `t`, at which it touches the edge at
`i tp`, with contacts from above before `t`. Then `F0` puts `tp` in its half disc, and for every small half disc at `tp`
the lines `G` from the points `i x`, `x` just above `tp`, that follow `F0` after meeting it, run along `A` around `t`. -/
def LowGeom : Prop :=
  ∀ (A F0 : Curve) (a0 t b0 tp c0 ε0 : ℝ), A.Simple → F0.Simple → 0 ≤ a0 → a0 < t → t < b0 → b0 ≤ 1 →
    (A.part a0 b0).subarc F0 → A.run t = pt ((tp:ℂ)*Complex.I) → ContactsAbove A t tp →
    (∀ u ∈ Icc a0 b0, ∃ z : ℂ, A.run u = pt z ∧ 0 ≤ z.re) →
    (∀ v ∈ unitInterval, ∃ z : ℂ, F0.run v = pt z) → (∀ v ∈ Ico (0:ℝ) 1, F0.run v ∈ stripD c0 ε0) →
    |tp - c0| < ε0 ∧ ∃ η0 > (0:ℝ), ∀ c ε : ℝ, 0 < ε → ε < η0 → |tp - c| < ε →
      ∃ δ0 > (0:ℝ), ∀ x ∈ Ioo tp (tp+δ0), ∀ G : Curve, G.Simple → G.run 0 = pt ((x:ℂ)*Complex.I) →
        (∀ u ∈ unitInterval, ∃ z : ℂ, G.run u = pt z ∧ 0 ≤ z.re) → G.run 1 ∉ stripD c ε →
        Follows2 F0 G (stripD c ε) → Along G A.run t

/-- **Stated lemma 2** (one turn). The line of angle `r/χ` from `i x` in the half disc at `c` is the line of angle `0`
from `i (x - 2π)` in the half disc at `c - 2π`, moved up one turn; the second word is legal with the first. -/
def LowTurn (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ c ε x : ℚ, (0:ℚ) < ε → 2*(ε:ℝ) < min π I.modulus → |(x:ℝ) - c| < ε →
    (yword p I c ε x).legal →
    ((I.edgeSteps p ((c:ℝ) - fullTurn) ε).word p.q (-((x:ℝ) - fullTurn)) 0).legal ∧
    ∀ᵐ h ∂I.gaussian p, edgeLineAt p I (lowAngle p) c ε x h =
      (edgeLineAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) h).map (atInfinity (deck 1))

/-- **Stated lemma 3** (one line of angle `0`, real root and real half disc). -/
def LowLine (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ c ε y : ℝ, 0 < ε → 2*ε < min π I.modulus → |y - c| < ε →
    ((I.edgeSteps p c ε).word p.q (-y) 0).legal →
    ∀ᵐ h ∂I.gaussian p, (edgeLineAt p I 0 c ε y h).Simple ∧
      (edgeLineAt p I 0 c ε y h).run 0 = pt ((y:ℂ)*Complex.I) ∧
      (∀ u ∈ unitInterval, ∃ z : ℂ, (edgeLineAt p I 0 c ε y h).run u = pt z ∧ 0 ≤ z.re) ∧
      (edgeLineAt p I 0 c ε y h).run 1 ∉ stripD c ε

/-- **Stated lemma 4** (two lines of angle `0`, real roots and real half discs). The line of the smaller disc follows the
line of the larger one after they meet. -/
def LowMerge (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ c0 ε0 y0 c ε y : ℝ,
    0 < ε0 → 2*ε0 < min π I.modulus → |y0 - c0| < ε0 → ((I.edgeSteps p c0 ε0).word p.q (-y0) 0).ready →
    0 < ε → 2*ε < min π I.modulus → |y - c| < ε → ((I.edgeSteps p c ε).word p.q (-y) 0).ready →
    |c - c0| + 2*ε ≤ 2*ε0 → |c - c0| + ε ≤ ε0 →
    ∀ᵐ h ∂I.gaussian p, Follows2 (edgeLineAt p I 0 c0 ε0 y0 h) (edgeLineAt p I 0 c ε y h) (stripD c ε)

/-! ### Curves under an injective continuous map -/

theorem map_clock {C : Curve} (hC : C.Simple) {F : Sph → Sph} (hFc : Continuous F) (hFi : Function.Injective F) :
    ∃ φ : unitInterval → unitInterval, StrictMono φ ∧ Function.Surjective φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ u : unitInterval, (C.map F).run (φ u) = F (C.run u)) ∧ (C.map F).Simple := by
  obtain ⟨φ, hm, -, hs, h0, h1, hr, -⟩ := IGBlueprint.Lib.N6_4.exists_map_clock (c := C) (F := F)
    isCompact_univ (subset_univ _) hFc.continuousOn hFi.injOn
    (IGBlueprint.Lib.N6_4.not_subsingleton_of_simple hC)
  refine ⟨φ, hm, hs, h0, h1, hr, fun x hx y hy hxy => ?_⟩
  obtain ⟨a, ha⟩ := hs ⟨x, hx⟩
  obtain ⟨b, hb⟩ := hs ⟨y, hy⟩
  have ex : (φ a : ℝ) = x := congrArg Subtype.val ha
  have ey : (φ b : ℝ) = y := congrArg Subtype.val hb
  rw [← ex, ← ey, hr, hr] at hxy
  have hab : a = b := Subtype.ext (hC a.2 b.2 (hFi hxy))
  rw [← ex, ← ey, hab]

theorem along_map {E : Curve} {f : ℝ → Sph} {t : ℝ} (h : Along E f t) {F : Sph → Sph} (hFc : Continuous F)
    (hFi : Function.Injective F) : Along (E.map F) (fun u => F (f u)) t := by
  obtain ⟨hE, a, b, ha, hat, htb, hb, σ, hσc, hσm, hσI, hσ⟩ := h
  obtain ⟨φ, hm, hs, -, -, hr, hS⟩ := map_clock hE hFc hFi
  set e : unitInterval ≃o unitInterval := hm.orderIsoOfSurjective φ hs with he
  have hec : Continuous fun v : ℝ => (φ (projIcc 0 1 zero_le_one v) : ℝ) :=
    continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)
  have hp : ∀ u (hu : u ∈ Icc a b), projIcc (0:ℝ) 1 zero_le_one (σ u) = ⟨σ u, hσI hu⟩ := fun u hu => projIcc_of_mem _ _
  refine ⟨hS, a, b, ha, hat, htb, hb, fun u => (φ (projIcc 0 1 zero_le_one (σ u)) : ℝ),
    hec.comp_continuousOn hσc, ?_, fun u _ => (φ _).2, fun u hu => ?_⟩
  · intro u hu v hv huv
    simp only [hp u hu, hp v hv]
    exact hm (show (⟨σ u, hσI hu⟩ : unitInterval) < ⟨σ v, hσI hv⟩ from hσm hu hv huv)
  · simp only [hp u hu]
    rw [hr ⟨σ u, hσI hu⟩, hσ u hu]

theorem follows2_map {E0 E : Curve} {S : Set Sph} (h0 : E0.Simple) (h1 : E.Simple) (h : Follows2 E0 E S)
    {F : Sph → Sph} (hFc : Continuous F) (hFi : Function.Injective F) : Follows2 (E0.map F) (E.map F) (F '' S) := by
  obtain ⟨φ0, hm0, hs0, -, -, hr0, -⟩ := map_clock h0 hFc hFi
  obtain ⟨φ, hm, hs, -, h1', hr, -⟩ := map_clock h1 hFc hFi
  intro _ _ hex s0 hs0m u0 hu0 he s1 hs1 hin
  have hex' : E.run 1 ∉ S := fun hmem => hex ⟨E.run 1, hmem, by
    have := hr 1
    rw [h1'] at this
    simpa using this.symm⟩
  obtain ⟨a0, ha0⟩ := hs0 ⟨s0, hs0m⟩
  obtain ⟨b0, hb0⟩ := hs ⟨u0, hu0⟩
  have hs1m : s1 ∈ unitInterval := ⟨hs0m.1.trans hs1.1, hs1.2⟩
  obtain ⟨a1, ha1⟩ := hs0 ⟨s1, hs1m⟩
  have ea0 : (φ0 a0 : ℝ) = s0 := congrArg Subtype.val ha0
  have ea1 : (φ0 a1 : ℝ) = s1 := congrArg Subtype.val ha1
  have eb0 : (φ b0 : ℝ) = u0 := congrArg Subtype.val hb0
  have he' : E0.run a0 = E.run b0 := hFi (by rw [← hr0 a0, ← hr b0, ea0, eb0, he])
  have ha01 : (a0:ℝ) ≤ a1 := by
    have : a0 ≤ a1 := hm0.le_iff_le.1 (show (φ0 a0 : ℝ) ≤ φ0 a1 by rw [ea0, ea1]; exact hs1.1)
    exact this
  have hin' : ∀ a ∈ Icc (a0:ℝ) a1, E0.run a ∈ S := by
    intro a ha
    have haI : a ∈ unitInterval := ⟨a0.2.1.trans ha.1, ha.2.trans a1.2.2⟩
    have h2 : (φ0 ⟨a, haI⟩ : ℝ) ∈ Icc s0 s1 := by
      rw [← ea0, ← ea1]
      exact ⟨hm0.monotone (show a0 ≤ ⟨a, haI⟩ from ha.1), hm0.monotone (show ⟨a, haI⟩ ≤ a1 from ha.2)⟩
    obtain ⟨w, hw, e⟩ := hin _ h2
    rw [hr0 ⟨a, haI⟩] at e
    exact hFi e ▸ hw
  obtain ⟨g, hgm, hgI, hg0, hge⟩ := h h0 h1 hex' a0 a0.2 b0 b0.2 he' a1 ⟨ha01, a1.2.2⟩ hin'
  set e0 : unitInterval ≃o unitInterval := hm0.orderIsoOfSurjective φ0 hs0 with he0
  set ψ : ℝ → ℝ := fun s => (e0.symm (projIcc 0 1 zero_le_one s) : ℝ) with hψ
  have hψm : ∀ s ∈ Icc s0 s1, ∀ s' ∈ Icc s0 s1, s < s' → ψ s < ψ s' := by
    intro s hs' s' hs'' hlt
    have m : ∀ s ∈ Icc s0 s1, s ∈ unitInterval := fun s hs => ⟨hs0m.1.trans hs.1, hs.2.trans hs1.2⟩
    simp only [hψ, projIcc_of_mem zero_le_one (m s hs'), projIcc_of_mem zero_le_one (m s' hs'')]
    exact e0.symm.strictMono (show (⟨s, m s hs'⟩ : unitInterval) < ⟨s', m s' hs''⟩ from hlt)
  have hψφ : ∀ a : unitInterval, ψ (φ0 a) = a := by
    intro a
    simp only [hψ, projIcc_val]
    exact congrArg Subtype.val (e0.symm_apply_apply a)
  have hψI : ∀ s ∈ Icc s0 s1, ψ s ∈ Icc (a0:ℝ) a1 ∧ (φ0 (projIcc 0 1 zero_le_one (ψ s)) : ℝ) = s := by
    intro s hs'
    have hsm : s ∈ unitInterval := ⟨hs0m.1.trans hs'.1, hs'.2.trans hs1.2⟩
    obtain ⟨a, ha⟩ := hs0 ⟨s, hsm⟩
    have ea : (φ0 a : ℝ) = s := congrArg Subtype.val ha
    have : ψ s = a := by rw [← ea]; exact hψφ a
    refine ⟨?_, by rw [this, projIcc_val, ea]⟩
    rw [this]
    refine ⟨?_, ?_⟩
    · exact (show a0 ≤ a from hm0.le_iff_le.1 (show (φ0 a0 : ℝ) ≤ φ0 a by rw [ea0, ea]; exact hs'.1))
    · exact (show a ≤ a1 from hm0.le_iff_le.1 (show (φ0 a : ℝ) ≤ φ0 a1 by rw [ea, ea1]; exact hs'.2))
  refine ⟨fun s => (φ (projIcc 0 1 zero_le_one (g (ψ s))) : ℝ), ?_, fun s _ => (φ _).2, ?_, fun s hs' => ?_⟩
  · intro s hs' s' hs'' hlt
    have h2 := hgm (hψI s hs').1 (hψI s' hs'').1 (hψm s hs' s' hs'' hlt)
    have m1 := hgI (hψI s hs').1
    have m2 := hgI (hψI s' hs'').1
    simp only [projIcc_of_mem zero_le_one m1, projIcc_of_mem zero_le_one m2]
    exact hm (show (⟨_, m1⟩ : unitInterval) < ⟨_, m2⟩ from h2)
  · have h2 : ψ s0 = a0 := by rw [← ea0]; exact hψφ a0
    simp only [h2, hg0, projIcc_val, eb0]
  · have m1 := hgI (hψI s hs').1
    simp only [projIcc_of_mem zero_le_one m1]
    rw [hr ⟨_, m1⟩, hge _ (hψI s hs').1]
    have h2 := hr0 (projIcc 0 1 zero_le_one (ψ s))
    rw [(hψI s hs').2] at h2
    rw [h2]
    congr 2
    have hψu : ψ s ∈ unitInterval := ⟨a0.2.1.trans (hψI s hs').1.1, (hψI s hs').1.2.trans a1.2.2⟩
    rw [projIcc_of_mem zero_le_one hψu]

/-! ### Rotated lines -/

theorem rot_image_halfD (c ε : ℝ) : rot '' halfD c ε = stripD c ε := by
  have h : ∀ w : ℂ, ‖-Complex.I*w - (c:ℂ)*Complex.I‖ = ‖w + (c:ℂ)‖ := by
    intro w
    rw [show -Complex.I*w - (c:ℂ)*Complex.I = -Complex.I*(w + c) by ring, norm_mul, norm_neg, Complex.norm_I, one_mul]
  ext q
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨-Complex.I*w, ⟨by simpa using hw.1, ?_⟩, (IGBlueprint.Lib.N79_1Edge.rot_pt w).symm⟩
    rw [h]
    exact hw.2
  · rintro ⟨z, hz, rfl⟩
    have e : -Complex.I*(Complex.I*z) = z := by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    refine ⟨pt (Complex.I*z), ⟨Complex.I*z, ⟨by simpa using hz.1, ?_⟩, rfl⟩, ?_⟩
    · rw [← h, e]
      exact hz.2
    · rw [IGBlueprint.Lib.N79_1Edge.rot_pt, e]

/-! ### The root -/

theorem continuous_deck_sph : Continuous (atInfinity (deck 1)) := by
  have h : Continuous (Homeomorph.addRight (fullTurn * ((1:ℤ):ℂ) * Complex.I)).onePointCongr :=
    Homeomorph.continuous _
  exact h

theorem injective_deck_sph : Function.Injective (atInfinity (deck 1)) :=
  Option.map_injective fun a b h => by
    unfold deck at h; exact add_right_cancel h

theorem oneCutLow_of_parts (p : PairParameters) (hp : p.good) (hG : LowGeom) (hTu : LowTurn p) (hLi : LowLine p)
    (hMe : LowMerge p) : OneCutLow p := by
  intro I hI
  have hm : I.marked := hI.1
  have hmod : 0 < I.modulus := hm.2.2.2.1
  have hf : I.EdgeFacts p := edgeFacts_marked p I hm
  have w : ∀ s, I.EdgeWords p s := fun s => edgeWords p I hp s
  have A1 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (c ε x : ℚ), I.refOk p s (.inr (c,ε,(x:ℝ))) →
      (I.rawLine p s c ε x h).Simple ∧ (I.rawLine p s c ε x h).run 0 = pt ((-(x:ℝ) : ℝ) : ℂ) ∧
      ∀ t ∈ unitInterval, (I.rawLine p s c ε x h).run t ∈ pt '' Metric.closedBall (-((c : ℝ) : ℂ)) ε := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : I.refOk p s (.inr (c,ε,(x:ℝ)))
    · filter_upwards [line_ae p I hf s (w s) c ε x hok] with h h1 _ using h1
    · exact ae_of_all _ fun h h1 => (hok h1).elim
  have A2 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (c ε x : ℚ), I.refOk p s (.inr (c,ε,(x:ℝ))) →
      ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) (pathAngle p s)).legal →
      (I.rawLine p s c ε x h).run 1 ∉ halfD c ε ∧
        ∀ t ∈ unitInterval, (I.rawLine p s c ε x h).run t ∈ closure half := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : I.refOk p s (.inr (c,ε,(x:ℝ)))
    · by_cases hl : ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) (pathAngle p s)).legal
      · filter_upwards [exit_ae p hp I hf s (w s) c ε x hok hl] with h h1 _ _ using h1
      · exact ae_of_all _ fun h _ h1 => (hl h1).elim
    · exact ae_of_all _ fun h h1 => (hok h1).elim
  have A3 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (c0 ε0 x0 c ε x : ℚ), I.refOk p s (.inr (c0,ε0,(x0:ℝ))) →
      I.refOk p s (.inr (c,ε,(x:ℝ))) → |(c:ℝ) - c0| + 2*ε ≤ 2*ε0 → |(c:ℝ) - c0| + ε ≤ ε0 →
      Follows2 (I.rawLine p s c0 ε0 x0 h) (I.rawLine p s c ε x h) (halfD c ε) ∧
      ((I.rawLine p s c0 ε0 x0 h).Simple → ∀ v ∈ Ico (0:ℝ) 1, (I.rawLine p s c0 ε0 x0 h).run v ∈ halfD c0 ε0) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun c0 => ae_all_iff.2 fun ε0 => ae_all_iff.2 fun x0 =>
      ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : I.refOk p s (.inr (c0,ε0,(x0:ℝ))) ∧ I.refOk p s (.inr (c,ε,(x:ℝ))) ∧
        |(c:ℝ) - c0| + 2*ε ≤ 2*ε0 ∧ |(c:ℝ) - c0| + ε ≤ ε0
    · filter_upwards [merge_ae p hp I hf s (w s) c0 ε0 x0 c ε x hok.1 hok.2.1 hok.2.2.1 hok.2.2.2]
        with h h1 _ _ _ _ using h1
    · exact ae_of_all _ fun h h1 h2 h3 h4 => (hok ⟨h1, h2, h3, h4⟩).elim
  have T : ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, (0:ℚ) < ε → 2*(ε:ℝ) < min π I.modulus → |(x:ℝ) - c| < ε →
      (yword p I c ε x).legal → edgeLineAt p I (lowAngle p) c ε x h =
        (edgeLineAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) h).map (atInfinity (deck 1)) := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : (0:ℚ) < ε ∧ 2*(ε:ℝ) < min π I.modulus ∧ |(x:ℝ) - c| < ε ∧ (yword p I c ε x).legal
    · filter_upwards [(hTu I hI c ε x hok.1 hok.2.1 hok.2.2.1 hok.2.2.2).2] with h h1 _ _ _ _ using h1
    · exact ae_of_all _ fun h h1 h2 h3 h4 => (hok ⟨h1, h2, h3, h4⟩).elim
  have L : ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, (0:ℚ) < ε → 2*(ε:ℝ) < min π I.modulus → |(x:ℝ) - c| < ε →
      (yword p I c ε x).legal →
      (edgeLineAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) h).Simple ∧
      (edgeLineAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) h).run 0 = pt ((((x:ℝ) - fullTurn : ℝ):ℂ)*Complex.I) ∧
      (∀ u ∈ unitInterval, ∃ z : ℂ, (edgeLineAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) h).run u = pt z ∧ 0 ≤ z.re) ∧
      (edgeLineAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) h).run 1 ∉ stripD ((c:ℝ) - fullTurn) ε := by
    refine ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : (0:ℚ) < ε ∧ 2*(ε:ℝ) < min π I.modulus ∧ |(x:ℝ) - c| < ε ∧ (yword p I c ε x).legal
    · have hleg := (hTu I hI c ε x hok.1 hok.2.1 hok.2.2.1 hok.2.2.2).1
      filter_upwards [hLi I hI ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) (by exact_mod_cast hok.1) hok.2.1
        (by rw [sub_sub_sub_cancel_right]; exact hok.2.2.1) hleg] with h h1 _ _ _ _ using h1
    · exact ae_of_all _ fun h h1 h2 h3 h4 => (hok ⟨h1, h2, h3, h4⟩).elim
  have M : ∀ᵐ h ∂I.gaussian p, ∀ c0 ε0 x0 c ε x : ℚ, I.refOk p false (.inr (c0,ε0,(x0:ℝ))) → (0:ℚ) < ε →
      2*(ε:ℝ) < min π I.modulus → |(x:ℝ) - c| < ε → (yword p I c ε x).legal →
      |((c:ℝ) - fullTurn) - c0| + 2*ε ≤ 2*ε0 → |((c:ℝ) - fullTurn) - c0| + ε ≤ ε0 →
      Follows2 (edgeLineAt p I 0 c0 ε0 x0 h) (edgeLineAt p I 0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) h)
        (stripD ((c:ℝ) - fullTurn) ε) := by
    refine ae_all_iff.2 fun c0 => ae_all_iff.2 fun ε0 => ae_all_iff.2 fun x0 =>
      ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ae_all_iff.2 fun x => ?_
    by_cases hok : I.refOk p false (.inr (c0,ε0,(x0:ℝ))) ∧ (0:ℚ) < ε ∧ 2*(ε:ℝ) < min π I.modulus ∧
        |(x:ℝ) - c| < ε ∧ (yword p I c ε x).legal ∧ |((c:ℝ) - fullTurn) - c0| + 2*ε ≤ 2*ε0 ∧
        |((c:ℝ) - fullTurn) - c0| + ε ≤ ε0
    · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hok
      have hleg := (hTu I hI c ε x h1 h2 h3 h4).1
      obtain ⟨g1, g2, g3, -, g5⟩ := id h0
      have g5' : ((I.edgeSteps p c0 ε0).word p.q (-(x0:ℝ)) 0).ready := by
        have e : pathAngle p false = 0 := by simp [pathAngle]
        rwa [e] at g5
      filter_upwards [hMe I hI c0 ε0 x0 ((c:ℝ) - fullTurn) ε ((x:ℝ) - fullTurn) (by exact_mod_cast g1) g2 g3 g5'
        (by exact_mod_cast h1) h2 (by rw [sub_sub_sub_cancel_right]; exact h3)
        (IGBlueprint.Lib.N5_2.ready_of_legal hleg) h5 h6] with h k _ _ _ _ _ _ _ using k
    · exact ae_of_all _ fun h h1 h2 h3 h4 h5 h6 h7 => (hok ⟨h1, h2, h3, h4, h5, h6, h7⟩).elim
  filter_upwards [A1, A2, A3, T, L, M] with h a1 a2 a3 tur lin mer
  intro hr2 tp htp
  have eang : pathAngle p false = 0 := by simp [pathAngle]
  -- the line of the cut that a line before follows at a contact with the edge, rotated
  have datum : ∀ (s : Bool) (A : Curve), I.lineBefore p h s A → ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base →
      A.Simple ∧ ∃ (c0 ε0 x0 : ℚ) (a0 b0 : ℝ), I.refOk p s (.inr (c0,ε0,(x0:ℝ))) ∧ 0 ≤ a0 ∧ a0 < t ∧ t < b0 ∧ b0 ≤ 1 ∧
        (A.part a0 b0).subarc ((I.rawLine p s c0 ε0 x0 h).map rot) ∧ (I.rawLine p s c0 ε0 x0 h).Simple ∧
        (∀ v ∈ unitInterval, ∃ z : ℂ, ((I.rawLine p s c0 ε0 x0 h).map rot).run v = pt z) ∧
        (∀ v ∈ Ico (0:ℝ) 1, ((I.rawLine p s c0 ε0 x0 h).map rot).run v ∈ stripD c0 ε0) ∧
        (∀ u ∈ Icc a0 b0, ∃ z : ℂ, A.run u = pt z ∧ 0 ≤ z.re) := by
    intro s A hA t ht hbase
    obtain ⟨hAs, -, -, hAtr, hfol⟩ := hA
    obtain ⟨c0, ε0, y0, a0, b0, hε0, h20, hy0, hcase, hready0, htb0, hb01, hsub⟩ :=
      hfol.2 t ⟨ht.1.le, ht.2⟩ hbase
    rcases hcase with ⟨h', -, -⟩ | ⟨ha0, ha0t, x0, rfl⟩
    · exact absurd h' ht.1.ne'
    have hok0 : I.refOk p s (.inr (c0,ε0,(x0:ℝ))) := ⟨hε0, h20, hy0, Or.inr ⟨x0, rfl⟩, hready0⟩
    obtain ⟨hE0s, -, hE0b⟩ := a1 s c0 ε0 x0 hok0
    have hstay := (a3 s c0 ε0 x0 c0 ε0 x0 hok0 hok0 (by rw [sub_self, abs_zero, zero_add])
      (by rw [sub_self, abs_zero, zero_add])).2 hE0s
    have hL0 : I.edgeLine p s c0 ε0 x0 h = (I.rawLine p s c0 ε0 x0 h).map rot :=
      IGBlueprint.Lib.N79_1Edge.map_eq_rot fun t ht => IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hE0b t ht)
    rw [hL0] at hsub
    obtain ⟨φ, -, hφs, h0', h1', hr, -⟩ := map_clock hE0s IGBlueprint.Lib.N79_1Edge.continuous_rot
      IGBlueprint.Lib.N79_1Edge.injective_rot
    have hfin : ∀ v ∈ unitInterval, ∃ z : ℂ, (I.rawLine p s c0 ε0 x0 h).run v = pt z := by
      intro v hv
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hE0b v hv))
      exact ⟨z, hz.symm⟩
    refine ⟨hAs, c0, ε0, x0, a0, b0, hok0, ha0.le, ha0t, htb0, hb01.le, hsub, hE0s, fun v hv => ?_,
      fun v hv => ?_, fun u hu => ?_⟩
    · obtain ⟨u, hu⟩ := hφs ⟨v, hv⟩
      have e : (φ u : ℝ) = v := congrArg Subtype.val hu
      obtain ⟨z, hz⟩ := hfin u u.2
      refine ⟨-Complex.I*z, ?_⟩
      rw [← e, hr u, hz, IGBlueprint.Lib.N79_1Edge.rot_pt]
    · have hvI : v ∈ unitInterval := ⟨hv.1, hv.2.le⟩
      obtain ⟨u, hu⟩ := hφs ⟨v, hvI⟩
      have e : (φ u : ℝ) = v := congrArg Subtype.val hu
      have hu1 : (u:ℝ) < 1 := by
        refine lt_of_le_of_ne u.2.2 fun e1 => ?_
        have : u = 1 := Subtype.ext e1
        rw [this, h1'] at e
        exact hv.2.ne e.symm
      rw [← rot_image_halfD, ← e, hr u]
      exact mem_image_of_mem _ (hstay u ⟨u.2.1, hu1⟩)
    · have huI : u ∈ unitInterval := ⟨ha0.le.trans hu.1, hu.2.trans hb01.le⟩
      have h2 : A.run u ∈ I.strip ∪ I.base := hAtr ⟨u, huI, rfl⟩
      rcases h2 with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
      · exact ⟨z, e.symm, hz.1.le⟩
      · exact ⟨z, e.symm, le_of_eq (Eq.symm hz)⟩
  have hbase : ∀ y : ℝ, pt ((y:ℂ)*Complex.I) ∈ I.base := fun y => ⟨_, by simp, rfl⟩
  have hπm : (0:ℝ) < min π I.modulus/2 := by have := lt_min Real.pi_pos hmod; linarith
  refine ⟨fun A hA t ht hAt hcont => ?_, fun B hB T₀ hT₀ hBt hcont => ?_⟩
  · -- line 1, at the height `tp - 2π`
    obtain ⟨hAs, c0, ε0, x0, a0, b0, hok0, ha0, ha0t, htb0, hb01, hsub, hE0s, hfin, hstay, hre⟩ :=
      datum false A hA t ht (hAt ▸ hbase _)
    obtain ⟨-, -, hE0b⟩ := a1 false c0 ε0 x0 hok0
    have hF0 : edgeLineAt p I 0 c0 ε0 x0 h = (I.rawLine p false c0 ε0 x0 h).map rot := by
      rw [← eang]
      exact IGBlueprint.Lib.N79_1Edge.map_eq_rot fun t ht => IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hE0b t ht)
    obtain ⟨htp0, η0, hη0, geo⟩ := hG A _ a0 t b0 (tp - fullTurn) c0 ε0 hAs
      (IGBlueprint.Lib.N79_1Edge.rot_simple hE0s) ha0 ha0t htb0 hb01 hsub hAt hcont hre hfin hstay
    rw [← hF0] at geo
    set ρ0 := (ε0:ℝ) - |tp - fullTurn - c0| with hρ0
    have hρ0p : 0 < ρ0 := by rw [hρ0]; linarith
    refine ⟨min η0 (min (ρ0/4) (min (min ((tp - I.driver)/4) ((I.force - tp)/4)) (min π I.modulus/2))),
      lt_min hη0 (lt_min (by linarith) (lt_min (lt_min (by linarith [htp.1]) (by linarith [htp.2])) hπm)),
      fun c ε hε hεη htpc => ?_⟩
    simp only [lt_min_iff] at hεη
    obtain ⟨hη1, hη2, ⟨hη3, hη4⟩, hη5⟩ := hεη
    have hε' : (0:ℝ) < ε := by exact_mod_cast hε
    have h2ε : 2*(ε:ℝ) < min π I.modulus := by linarith
    have htpc' := abs_lt.1 htpc
    have etp : tp - fullTurn - ((c:ℝ) - fullTurn) = tp - c := by ring
    obtain ⟨δ0, hδ0, geo'⟩ := geo ((c:ℝ) - fullTurn) ε hε' hη1 (by rw [etp]; exact htpc)
    set σ := (ε:ℝ) - |tp - c| with hσ
    have hσp : 0 < σ := by rw [hσ]; linarith
    refine ⟨Ioo tp (tp + min δ0 σ), isOpen_Ioo, ⟨min δ0 σ, lt_min hδ0 hσp, subset_closure⟩, fun x hx => ?_⟩
    have hx1 := hx.1
    have hx2 : (x:ℝ) < tp + δ0 := lt_of_lt_of_le hx.2 (by have := min_le_left δ0 σ; linarith)
    have hx3 : (x:ℝ) < tp + σ := lt_of_lt_of_le hx.2 (by have := min_le_right δ0 σ; linarith)
    have hxc : |(x:ℝ) - c| < ε := by
      have h1 := abs_sub_le (x:ℝ) tp c
      have h2 : |(x:ℝ) - tp| < σ := by rw [abs_lt]; constructor <;> linarith
      have h3 : |tp - (c:ℝ)| = ε - σ := by rw [hσ]; ring
      linarith
    have hleg : (yword p I c ε x).legal :=
      word_legal_low p hp hr2 I hm c ε x hε (by linarith) (by linarith) _
        (by rw [lowAngle_chi p hp]; exact hp.2.1.trans hp.2.2) (by rw [lowAngle_chi p hp])
    obtain ⟨gS, g0, gre, gex⟩ := lin c ε x hε h2ε hxc hleg
    have hcc : |((c:ℝ) - fullTurn) - c0| ≤ |tp - c| + |tp - fullTurn - c0| := by
      have h1 := abs_sub_le ((c:ℝ) - fullTurn) (tp - fullTurn) c0
      rwa [abs_sub_comm ((c:ℝ) - fullTurn) (tp - fullTurn), etp] at h1
    have hnest : |((c:ℝ) - fullTurn) - c0| + 2*ε ≤ 2*ε0 := by linarith [abs_nonneg (tp - fullTurn - (c0:ℝ))]
    have hnest1 : |((c:ℝ) - fullTurn) - c0| + ε ≤ ε0 := by linarith
    have hfol := mer c0 ε0 x0 c ε x hok0 hε h2ε hxc hleg hnest hnest1
    have hal := geo' ((x:ℝ) - fullTurn) ⟨by linarith, by linarith⟩ _ gS g0 gre gex hfol
    rw [tur c ε x hε h2ε hxc hleg]
    exact along_map hal continuous_deck_sph injective_deck_sph
  · -- line 2, at the height `tp`
    obtain ⟨hBs, c0, ε0, x0, a0, b0, hok0, ha0, ha0t, htb0, hb01, hsub, hE0s, hfin, hstay, hre⟩ :=
      datum true B hB T₀ hT₀ (hBt ▸ hbase _)
    obtain ⟨htp0, η0, hη0, geo⟩ := hG B _ a0 T₀ b0 tp c0 ε0 hBs
      (IGBlueprint.Lib.N79_1Edge.rot_simple hE0s) ha0 ha0t htb0 hb01 hsub hBt hcont hre hfin hstay
    set ρ0 := (ε0:ℝ) - |tp - c0| with hρ0
    have hρ0p : 0 < ρ0 := by rw [hρ0]; linarith
    refine ⟨min η0 (min (ρ0/4) (min (min ((tp - I.driver)/4) ((I.force - tp)/4)) (min π I.modulus/2))),
      lt_min hη0 (lt_min (by linarith) (lt_min (lt_min (by linarith [htp.1]) (by linarith [htp.2])) hπm)),
      fun c ε hε hεη htpc => ?_⟩
    simp only [lt_min_iff] at hεη
    obtain ⟨hη1, hη2, ⟨hη3, hη4⟩, hη5⟩ := hεη
    have hε' : (0:ℝ) < ε := by exact_mod_cast hε
    have h2ε : 2*(ε:ℝ) < min π I.modulus := by linarith
    have htpc' := abs_lt.1 htpc
    obtain ⟨δ0, hδ0, geo'⟩ := geo c ε hε' hη1 htpc
    set σ := (ε:ℝ) - |tp - c| with hσ
    have hσp : 0 < σ := by rw [hσ]; linarith
    refine ⟨Ioo tp (tp + min δ0 σ), isOpen_Ioo, ⟨min δ0 σ, lt_min hδ0 hσp, subset_closure⟩, fun x hx => ?_⟩
    have hx1 := hx.1
    have hx2 : (x:ℝ) < tp + δ0 := lt_of_lt_of_le hx.2 (by have := min_le_left δ0 σ; linarith)
    have hx3 : (x:ℝ) < tp + σ := lt_of_lt_of_le hx.2 (by have := min_le_right δ0 σ; linarith)
    have hxc : |(x:ℝ) - c| < ε := by
      have h1 := abs_sub_le (x:ℝ) tp c
      have h2 : |(x:ℝ) - tp| < σ := by rw [abs_lt]; constructor <;> linarith
      have h3 : |tp - (c:ℝ)| = ε - σ := by rw [hσ]; ring
      linarith
    have hleg : ((I.edgeSteps p c ε).word p.q (-(x:ℝ)) (pathAngle p true)).legal :=
      word_legal_low p hp hr2 I hm c ε x hε (by linarith) (by linarith) _
        (by rw [pathAngle_true_chi p hp]; exact hp.2.1) (by rw [pathAngle_true_chi p hp]; exact hp.2.2.le)
    have hok : I.refOk p true (.inr (c,ε,(x:ℝ))) :=
      ⟨hε, h2ε, hxc, Or.inr ⟨x, rfl⟩, IGBlueprint.Lib.N5_2.ready_of_legal hleg⟩
    obtain ⟨hEs, hE0, hEb⟩ := a1 true c ε x hok
    obtain ⟨hex, hEh⟩ := a2 true c ε x hok hleg
    have hnest : |(c:ℝ) - c0| + 2*ε ≤ 2*ε0 ∧ |(c:ℝ) - c0| + ε ≤ ε0 := by
      have h1 := abs_sub_le (c:ℝ) tp c0
      rw [abs_sub_comm (c:ℝ) tp] at h1
      constructor <;> linarith [abs_nonneg (tp - (c0:ℝ))]
    have hfol2 := (a3 true c0 ε0 x0 c ε x hok0 hok hnest.1 hnest.2).1
    set E := I.rawLine p true c ε x h with hEd
    have hL : lineOf p I h true (.inr (c,ε,(x:ℝ))) = E.map rot :=
      IGBlueprint.Lib.N79_1Edge.map_eq_rot fun t ht => IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hEb t ht)
    rw [hL]
    obtain ⟨φ, -, hφs, h0', h1', hr, hS⟩ := map_clock hEs IGBlueprint.Lib.N79_1Edge.continuous_rot
      IGBlueprint.Lib.N79_1Edge.injective_rot
    have hfinE : ∀ v ∈ unitInterval, ∃ z : ℂ, E.run v = pt z := by
      intro v hv
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (IGBlueprint.Lib.N79_1Edge.ne_infty_of_mem (hEb v hv))
      exact ⟨z, hz.symm⟩
    refine geo' x ⟨hx1, hx2⟩ _ hS ?_ ?_ ?_ ?_
    · have h2 := hr 0
      rw [h0'] at h2
      rw [show ((0:ℝ)) = ((0:unitInterval):ℝ) from rfl, h2, show E.run ((0:unitInterval):ℝ) = E.run 0 from rfl, hE0,
        IGBlueprint.Lib.N79_1Edge.rot_pt]
      congr 1
      push_cast
      ring
    · intro u hu
      obtain ⟨v, hv⟩ := hφs ⟨u, hu⟩
      have e : (φ v : ℝ) = u := congrArg Subtype.val hv
      obtain ⟨z, hz⟩ := hfinE v v.2
      refine ⟨-Complex.I*z, ?_, ?_⟩
      · rw [← e, hr v, hz, IGBlueprint.Lib.N79_1Edge.rot_pt]
      · simpa using im_of_pt_mem (hz ▸ hEh v v.2)
    · rw [← rot_image_halfD]
      have h2 := hr 1
      rw [h1'] at h2
      rw [show ((1:ℝ)) = ((1:unitInterval):ℝ) from rfl, h2]
      rintro ⟨q, hq, e⟩
      exact hex (IGBlueprint.Lib.N79_1Edge.injective_rot e ▸ hq)
    · rw [← rot_image_halfD]
      exact follows2_map hE0s hEs hfol2 IGBlueprint.Lib.N79_1Edge.continuous_rot IGBlueprint.Lib.N79_1Edge.injective_rot

end IGBlueprint.Root79Line2
