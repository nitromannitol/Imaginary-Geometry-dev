import IGBlueprint.Lib.N72_4FinPrb
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N76_1FinAreaEnd

/-!
# Node 72.8, `LandStage`: the held stage along a wall

`Wlk`: the path `X`, moved by `z`, runs along the wall `A` between two times. `follow`: if the field of a second sample of the same word agrees with the field of the probe
in the half disc of the probe, then its path runs along the wall as well; this is the rigidity of the samples (`N62_8Fin.Rigid`). `probe_at`: probes from rational points
which are as close to the contact as we like.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_4Fin (gap Fut Probe Joins hb rad TestFamily Prb.Jn Prb.Good dfl)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)

/-- **The path `X` runs along `A` after a move by `z`.** -/
structure Wlk (A : Curve) (z : ℝ) (X : Curve) (v b : ℝ) (ω : ℝ → ℝ) : Prop where
  cont : ContinuousOn ω (Icc v b)
  mono : StrictMonoOn ω (Icc v b)
  maps : MapsTo ω (Icc v b) (Ioo 0 1)
  run : ∀ r ∈ Icc v b, translate (z : ℂ) (X.run (ω r)) = A.run r

theorem sites_adj (h h' : ℝ) (s : Side) {y : ℝ} (hy : y ∈ (Word.adjacent h h').sites s) : y = 0 := by
  obtain ⟨b, hb⟩ := hy
  cases s
  · have h1 : (y, b) ∈ [((0 : ℝ), h)] := hb
    simp only [List.mem_singleton, Prod.mk.injEq] at h1; exact h1.1
  · have h1 : (y, b) ∈ [((0 : ℝ), h')] := hb
    simp only [List.mem_singleton, Prod.mk.injEq] at h1; exact h1.1

/-- **The path of a second sample with the field of the probe follows the wall.** -/
theorem follow {k h : ℝ} {S : Set Sample} (hS : Rigid k S) {T : TestFamily} {c : ℝ} (hc : 1 < c) {A : Curve} {t z R : ℝ} (hR : 0 < R) {f : Fld (hb z R)} {C : Curve} {G : HField}
    {B : Curve} {v b c₁ c₂ : ℝ} {θ : ℝ → ℝ} (hJ : Prb.Jn k h T c A t z R f C G B v b c₁ c₂ θ) (m1 : (Word.adjacent h (-2-h), (C, G)) ∈ S) {X : Curve} {g : HField}
    (m2 : (Word.adjacent h (-2-h), (X, g)) ∈ S) (hg : restrictField (hCap R) g = restrictField (hCap R) G) : ∃ ω, Wlk A z X v b ω := by
  have hvb : v ≤ b := (hJ.vt.trans hJ.tb).le
  obtain ⟨t₁, ht₁, σ, s0, sc, sm, smap, srun, ζ, e1, e2⟩ := hS _ _ _ _ _ _ m1 m2 rfl (fun z => z) (fun _ => 0) R hR (by fun_prop) (injOn_id _) rfl (fun z hz => hz.1)
    (by fun_prop) (fun z _ => by simp) (fun x _ => by simp) (fun s y hy _ => sites_adj _ _ s hy) (fun s y hy _ _ _ => sites_adj _ _ s hy) (by
      rw [← hg]
      unfold coordField
      exact (N4_6.pullAdd_id (V := hCap R) (by
        intro w hw
        have h1 : w ∈ points (hCap R) := hw
        rw [N27_1Q3.points_hCap] at h1; exact h1.1)
        _ (fun _ => by simp) g).symm) (R / c) ⟨div_pos hR (one_pos.trans hc), div_lt_self hR hc⟩
  have hc2 : c₂ < t₁ := by
    by_contra hn
    have h1 : C.run t₁ ∈ (C.part 0 c₂).trace := by
      rw [N60_4Fin.part_tr C le_rfl (hJ.mv.pos.trans hJ.lt).le hJ.mv.lt.le]; exact ⟨t₁, ⟨ht₁.1.le, not_lt.1 hn⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := hJ.small h1
    rw [e1] at e
    obtain rfl : y = ζ := OnePoint.coe_injective e
    exact absurd (mem_ball_zero_iff.1 hy) (not_lt.2 e2)
  have mθ : ∀ r ∈ Icc v b, θ r ∈ Icc 0 t₁ := fun r hr => ⟨hJ.mv.pos.le.trans (hJ.mv.mem hr).1, (hJ.mv.mem hr).2.trans hc2.le⟩
  refine ⟨fun r => σ (θ r), sc.comp (hJ.mv.cont hvb) mθ, fun r hr r' hr' h => sm (mθ r hr) (mθ r' hr') (hJ.mv.mono hr hr' h), fun r hr => ⟨?_, (smap (mθ r hr)).2⟩, fun r hr => ?_⟩
  · rw [← s0]; exact sm ⟨le_rfl, ht₁.1.le⟩ (mθ r hr) (hJ.mv.pos.trans_le (hJ.mv.mem hr).1)
  · obtain ⟨w, -, -, e3, e4⟩ := srun _ (mθ r hr)
    rw [e4, ← hJ.mv.run r hr, e3]

/-- The property which is asked for the samples of the word of a wall and a cell. -/
def Tok (S : Set Sample) (p : ConeProfile) (c : ℝ) (𝒯 : Side → ℕ → TestFamily) (B : (s : Side) → (j : ℕ) → (q : ℚ) → Set (Fld (hCap (rad q)))) : Prop :=
  ∀ s j, let h := gap p s j / lam (dual p.K) - 2
    ∀ v : Curve × HField, (Word.adjacent h (-2-h)).ready → (Word.adjacent h (-2-h), v) ∈ 𝒯 s j → Prb.Good (dual p.K) h univ c v.1 v.2 ∧ (Word.adjacent h (-2-h), v) ∈ S ∧
      ∀ q : ℚ, restrictField (hCap (rad q)) v.2 ∉ B s j q

/-- **The probes close to a contact.** -/
theorem probe_at {p : ConeProfile} {S : Set Sample} {c : ℝ} (hc : 1 < c) {𝒯 : Side → ℕ → TestFamily} {B : (s : Side) → (j : ℕ) → (q : ℚ) → Set (Fld (hCap (rad q)))}
    (hT : Tok S p c 𝒯 B) {u : DiskPair} {d : IGBlueprint.ConeCollision} (hd : Fut p u d) {s : Side} {j : ℕ} (hj : 1 ≤ j) (hg : 0 < gap p s j) {f : (q : ℝ) → Fld (hb q (rad q))}
    (hP : ∀ t, t ∈ d.trueVisits s j → ∀ ε > 0, ∃ δ > 0, ∀ q : ℚ, (q : ℝ) ∈ Ioo (d.reading s t) (d.reading s t + δ) →
      realPt q ∉ (d.walls s).trace → ∃ C G, Probe (dual p.K) (gap p s j / lam (dual p.K) - 2) (𝒯 s j) q (rad q) (f q) C G ∧
        Joins (C.map (translate ((q : ℝ) : ℂ))) (d.walls s) (d.reading s t) ε t) {t : ℝ} (ht : t ∈ d.trueVisits s j) :
    (∀ c < t, ∃ q ∈ Ioo c t, q ∉ d.trueVisits s j) ∧ ∃ ρ > 0, ∀ δ > 0, ∃ q : ℚ, (q : ℝ) ∈ Ioo (d.reading s t) (d.reading s t + δ) ∧ ρ ≤ rad q ∧
      ∃ C G Z v b c₁ c₂ θ, Prb.Jn (dual p.K) (gap p s j / lam (dual p.K) - 2) univ c (d.walls s) t q (rad q) (f q) C G Z v b c₁ c₂ θ ∧
        (Word.adjacent (gap p s j / lam (dual p.K) - 2) (-2-(gap p s j / lam (dual p.K) - 2))).ready ∧
        (Word.adjacent (gap p s j / lam (dual p.K) - 2) (-2-(gap p s j / lam (dual p.K) - 2)), (C, G)) ∈ 𝒯 s j := by
  have hn : ∀ c < t, ∃ q ∈ Ioo c t, q ∉ d.trueVisits s j := by
    refine N72_4Fin.Prb.not_run hd hj hg (fun t' ht' => ?_) ht
    obtain ⟨δ, hδ, h1⟩ := hP t' ht' 1 one_pos
    refine ⟨δ, hδ, fun y hy hoff => ?_⟩
    obtain ⟨C, G, hQ, hJ⟩ := h1 y hy hoff
    exact N72_4Fin.Prb.run_off (hT s j (C, G) hQ.ready hQ.mem).1 hJ
  refine ⟨hn, ?_⟩
  set x := d.reading s t with hx
  have hcx : x ∈ Ioo ((j:ℝ) - 1) (j + d.foot) := N72_4Fin.Prb.cell ht
  set m := (j + d.foot - x)/2 with hmd
  have hm0 : 0 < m := by rw [hmd]; linarith [hcx.2]
  set ρ := min (x - (j - 1)) m / 2 with hρ
  have hρ0 : 0 < ρ := half_pos (lt_min (by linarith [hcx.1]) hm0)
  have hc0 : 0 < c := one_pos.trans hc
  set ε' := ρ / c / 2 with hε'
  have hε0 : 0 < ε' := half_pos (div_pos hρ0 hc0)
  obtain ⟨δ, hδ, h1⟩ := hP t ht ε' hε0
  refine ⟨ρ, hρ0, fun δ' hδ' => ?_⟩
  obtain ⟨q, hq, hoff⟩ := N72_4Fin.Prb.off_right hd hj hg ht hn (δ := min δ' (min δ (min m ε'))) (lt_min hδ' (lt_min hδ (lt_min hm0 hε0)))
  have k1 : (q : ℝ) < x + δ' := hq.2.trans_le (by linarith [min_le_left δ' (min δ (min m ε'))])
  have k2 : (q : ℝ) < x + min δ (min m ε') := hq.2.trans_le (by linarith [min_le_right δ' (min δ (min m ε'))])
  have k3 : (q : ℝ) < x + δ := k2.trans_le (by linarith [min_le_left δ (min m ε')])
  have k4 : (q : ℝ) < x + min m ε' := k2.trans_le (by linarith [min_le_right δ (min m ε')])
  have hrad : ρ ≤ rad q := N72_4Fin.Prb.rad_low hd.root.foot.2 hcx ⟨hq.1, k4.trans_le (by linarith [min_le_left m ε'])⟩
  obtain ⟨C, G, hQ, hJ⟩ := h1 q ⟨hq.1, k3⟩ hoff
  have h2 : 2*ε' ≤ rad q / c := by
    rw [hε', mul_div_cancel₀ _ two_ne_zero]; exact div_le_div_of_nonneg_right hrad hc0.le
  obtain ⟨Z, v, b, c₁, c₂, θ, hJn⟩ := N72_4Fin.Prb.joined (fun v hv => (hT s j v hQ.ready hv).1) (hd.root.walls s).2.1 (by
    rw [abs_lt]; exact ⟨by linarith [hq.1], by linarith [k4, min_le_right m ε']⟩) h2 hQ hJ
  exact ⟨q, ⟨hq.1, k1⟩, hrad, C, G, Z, v, b, c₁, c₂, θ, hJn, hQ.ready, hQ.mem⟩

end IGBlueprint.Lib.N72_8Fin.Lst
