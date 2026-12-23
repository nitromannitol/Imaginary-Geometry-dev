import IGBlueprint.Lib.N50_2FinYAft
import IGBlueprint.Lib.N50_2FinYInv

/-!
# Node 50.2, step `LowStep`: the lower disks at the place of a target, almost surely

`aft_ae`: almost surely, each scaled lower disk of the place `p` of the target `u` in the upper disk of the mark `z` has a typical field and the block of this
field, up to an index shift. The similarity `x ↦ a x + β` is fixed, with a typical factor `a`; the image field has the same law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N50_2Fin.LastZ
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (prj Fit Two flw)

variable {K : ℝ} {Ψ : HField → Prop}

theorem sec_eq (hk : flowing (dual K)) (L : PlaneField → Ray) (h : PlaneField) :
    wallSection (dual K) L id h = shift h ((L h).groundIndex * period (dual K)) := by
  rw [← per_eq hk]; rfl

theorem aft_ae (I : Inp) (hK : narrow K) {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {u₀ : ℂ} (S : Sites q u₀) (T : ∀ i, Two (dual K) (q i) (L i) (R i))
    (hΨ : ∀ᵐ g ∂(criticalPair K).field K, Ψ g) (z : ℂ) {u : ℂ} (hu : u ∈ H) :
    ∀ᵐ h ∂plaw (sd (dual K)), ∀ (C l : Lens) (d₀ d : Walls) (p : ℂ), Len (ctr (dual K) h) z (dual K) d₀ .right C →
      Sm (ctr (dual K) h) ((ctr (dual K) h).through z) z → C.scaled → C.project u + z = p → Len (ctr (dual K) h) p (dual K) d .left l →
      Sm (ctr (dual K) h) ((ctr (dual K) h).through p) p → l.scaled → ∃ m : ℤ, Lows K Ψ l p (ctr (dual K) h) h m := by
  have hk := flw hK.1
  have h2 := N48_1Fin.dual_wide hK
  -- a typical factor
  have g1 : ∀ᵐ r ∂(volume : Measure ℂ), ∀ m n : ℕ, planeList n ≠ 0 → ∀ᵐ h ∂plaw (sd (dual K)), ∀ i j (C l : Lens), Fit (dual K) (L i h) (R i h) C →
      z + planeList m ∈ points (C.window (q i)) → l.atWalls (dual K) (wls (L j h) (R j h)) .left → l.scaled →
        plq C (q i) (z + planeList m) u + r * planeList n ∈ points (l.window (q j)) →
        Good K Ψ ‖Function.invFunOn (prj l (q j)) H (plq C (q i) (z + planeList m) u + r * planeList n)‖⁻¹
          (l.lowerField (dual K) (q j) (wallSection (dual K) (L j) id h)) ∧
          l.lowerBlock (q j) (ctr (dual K) h) = pairedFill K (l.lowerField (dual K) (q j) (wallSection (dual K) (L j) id h)) :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun n => by
      by_cases hn : planeList n = 0
      · exact ae_of_all _ fun r h => absurd hn h
      · filter_upwards [typ_gen I hK S T hΨ (z + planeList m) hu hn] with r hr _ using hr
  have g0 : ∀ᵐ r ∂(volume : Measure ℂ), r ≠ 0 := by
    rw [ae_iff]; simp
  obtain ⟨a, ha, h3⟩ := (g0.and g1).exists
  have h4 : ∀ m : ℕ, ∀ᵐ h ∂plaw (sd (dual K)), ∃ β : ℂ, a * (z + planeList m) + β = z + planeList m ∧
      (∃ τ : ℝ, ∀ t, a * (ctr (dual K) h).η t + β = (ctr (dual K) (bk (dual K) a β h)).η (‖a‖ ^ 2 * t + τ)) ∧
      Geo (dual K) q (L · (bk (dual K) a β h)) (R · (bk (dual K) a β h)) (ctr (dual K) (bk (dual K) a β h)) ∧
      ∀ n : ℕ, planeList n ≠ 0 → ∀ i j (C l : Lens), Fit (dual K) (L i (bk (dual K) a β h)) (R i (bk (dual K) a β h)) C →
      z + planeList m ∈ points (C.window (q i)) → l.atWalls (dual K) (wls (L j (bk (dual K) a β h)) (R j (bk (dual K) a β h))) .left → l.scaled →
        plq C (q i) (z + planeList m) u + a * planeList n ∈ points (l.window (q j)) →
        Good K Ψ ‖Function.invFunOn (prj l (q j)) H (plq C (q i) (z + planeList m) u + a * planeList n)‖⁻¹
          (l.lowerField (dual K) (q j) (wallSection (dual K) (L j) id (bk (dual K) a β h))) ∧
          l.lowerBlock (q j) (ctr (dual K) (bk (dual K) a β h)) =
            pairedFill K (l.lowerField (dual K) (q j) (wallSection (dual K) (L j) id (bk (dual K) a β h))) := fun m => by
    set β := z + planeList m - a * (z + planeList m) with hβ
    have mp := bk_law hk ha β
    filter_upwards [bk_ctr hk ha β, mp.quasiMeasurePreserving.ae (N36_2Fin.geo_ae I.h343 I.h344 hk S T),
      mp.quasiMeasurePreserving.ae (ae_all_iff.2 fun n => Filter.eventually_imp_distrib_left.2 (h3 m n))] with h k1 k2 k3
    exact ⟨β, by rw [hβ]; ring, k1, k2, k3⟩
  filter_upwards [ae_all_iff.2 h4] with h h5 C l d₀ d p hC hS hs hp hl hS' hs'
  obtain ⟨ζ₀, e1, e2, e3⟩ := hs
  obtain ⟨β, b1, ⟨τ, b2⟩, b3, b4⟩ := h5 (sInf {i | planeList i ∈ C.physical})
  obtain ⟨m₀, hm₀⟩ := bk_field hk ha β h
  refine aft_det hk h2 b3 S.dy ha (by positivity) b2 hm₀ b1 hu (g := fun j => (L j (bk (dual K) a β h)).groundIndex) ?_ hC hS e1 e2 (by rw [e3, add_comm]) hp hl hS' hs'
  rintro _ ⟨n, rfl⟩ hn i j C' l' q1 q2 q3 q4 q5
  have := b4 n hn i j C' l' q1 q2 q3 q4 q5
  rwa [sec_eq hk] at this

end IGBlueprint.Lib.N50_2Fin.LowY
