import IGBlueprint.Lib.N25_2Harm
import IGBlueprint.Lib.N28_4FinGerm
import IGBlueprint.Lib.PlaneTurn

/-!
# Node 28.4: the contact rule at fresh contacts of two plane rays of one field

`Fr x s`: the point `x s` is not an earlier point. `ae_fresh_rule`: node 27.5 for two rays read
from the same plane field, in positions, simultaneously at all fresh contacts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

/-- The point at time `s` is not a limit of the past outside each neighborhood of `s`. -/
def Fr (x : ℝ → ℂ) (s : ℝ) : Prop := ∀ N ∈ 𝓝 s, x s ∉ closure (x '' (Iic s \ N))

theorem Nice.fresh_iff {e : PlaneRay} (h : Nice e) {z : ℂ} {p : Seed} {θ : ℝ} {i j : ℤ} {s : ℝ} :
    (Passage.fromRay ⊤ z (e.addIndex j).sequence p θ i).fresh s ↔ Fr (pos e z) s := by
  have hI : (Passage.fromRay ⊤ z (e.addIndex j).sequence p θ i).I = univ := h.dom
  have hx : (Passage.fromRay ⊤ z (e.addIndex j).sequence p θ i).pos = pos e z :=
    funext h.pos_eq
  unfold Passage.fresh Passage.isolatedIn Fr
  rw [hI, hx, univ_inter]
  exact ⟨fun h1 => h1.2.2, fun h1 => ⟨h.isPath.arc s (by rw [hI]; trivial), self_mem_Iic, h1⟩⟩

/-- The ordinary seed. -/
abbrev sd (k : ℝ) : Seed := Seed.flow k 0 0

variable {k θ : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The capacity ray of angle `θ` seen from `z`. -/
def ray (F : WPField (sd k).r → PlaneRay) (θ : ℝ) (z : ℂ) (h : PlaneField) : PlaneRay :=
  F (nf (sd k).r z (θ * (sd k).σ) h)

/-- The position of the ray of angle `θ` started at `z`. -/
def ln (F : WPField (sd k).r → PlaneRay) (θ : ℝ) (z : ℂ) (h : PlaneField) : ℝ → ℂ :=
  pos (ray F θ z h) z

theorem good (hk : flowing k) : (sd k).good := PlaneTurn.flow_good hk

theorem ae_ray (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), Nice (ray F θ z h) :=
  ae_read (good hk) hF z _ (Q := fun y => Nice y.1) (ae_nice (good hk) hk.2)

theorem fits_plane (hk : flowing k) :
    (Background.plane (sd k).r).fits (sd k) :=
  ⟨Or.inr ⟨rfl, rfl, N21_2.seed_r_pos (good hk)⟩, isConnected_univ, fun _ => rfl⟩

/-- A sample over the plane field at every seed, with its reading. -/
theorem exists_ray_sample (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∃ S : PlaneField → Ray, Measurable S ∧
      RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id S ∧
      ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ z h).addIndex j).sequence := by
  obtain ⟨S, h1, h2, h3⟩ := exists_sample (good hk) hF z θ
  refine ⟨S, h1, h2, ?_⟩
  have hc := ae_read (good hk) hF z (θ * (sd k).σ)
    (Q := fun y => ∃ i : ℤ, (y.1.addIndex i).aligned (sd k) y.2.rep)
    (ae_entrance_aligned (good hk))
  have hr := N21_2.seed_r_pos (good hk)
  have hg := ae_ray hk hF θ z
  filter_upwards [h3, hc, hg] with h h4 ⟨i, h5⟩ hn
  set H := moveField (⊤ : Window) z (θ * (sd k).σ) h with hH
  set m := ⌊H (unitTest ⊤) / (sd k).r⌋
  have hrep : shift (nf (sd k).r z (θ * (sd k).σ) h).rep
      ((m : ℝ) * (sd k).r) = H := by
    change shift (reduceField (sd k).r H).rep ((m : ℝ) * (sd k).r) = H
    rw [N21_2.rep_reduce hr, N21_2.canon, N25_2Pin.shift_shift]
    have hm : ((-m : ℤ) : ℝ) * (sd k).r + (m : ℝ) * (sd k).r = 0 := by
      push_cast; ring
    rw [hm, N25_2Pin.shift_zero]
  have hal := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated (fun T => (hn.full.can.2 T).1) 0).1 h5 m
  change ((ray F θ z h).addIndex (i + m)).aligned _ (shift (nf (sd k).r z
    (θ * (sd k).σ) h).rep ((m : ℝ) * (sd k).r)) at hal
  rw [hrep] at hal
  exact ⟨i + m, h4 _ hal⟩

/-- **The rule at fresh contacts of two samples.** -/
theorem ae_fresh_local (h27 : Frozen27_5) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ : ℝ) {z w : ℂ} {S T : PlaneField → Ray}
    (hS : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id S)
    (hS' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, S h = ((ray F θ z h).addIndex j).sequence)
    (hT : RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) w θ id T)
    (hT' : ∀ᵐ h ∂plaw (sd k), ∃ j : ℤ, T h = ((ray F θ w h).addIndex j).sequence) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t,
      (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt (Passage.fromRay ⊤ w (T h) (sd k) θ 0) s t →
        ∃ (O : Window) (H : Fld O), LocalRule k (fun _ => univ) H
          (Passage.fromRay ⊤ z (S h) (sd k) θ 0) (Passage.fromRay ⊤ w (T h) (sd k) θ 0) s t := by
  have hprob := isProb_plaw (good hk)
  have hid : HasLawOn (plaw (sd k)) (id : PlaneField → PlaneField) (Background.plane (sd k).r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  -- all small sheets
  have key : ∀ (m n : ℕ) (N M : ℤ), ∀ᵐ h ∂plaw (sd k),
      let q := TopologicalSpace.denseSeq ℂ m
      z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) → w ∉ Metric.ball q (1 / ((n : ℝ) + 1)) →
      ∀ s t : ℝ,
        let A := Passage.fromRay ⊤ z (S h) (sd k) θ 0
        let B := Passage.fromRay ⊤ w (T h) (sd k) θ 0
        A.freshAt B s t → A.pos s ∈ points (ballWin q (1 / ((n : ℝ) + 1))) →
        (discSheet z q N).marked ⊤ (S h) s 0 → (discSheet w q M).marked ⊤ (T h) t 0 →
          LocalRule k (fun _ => univ) (restrictField (ballWin q (1 / ((n : ℝ) + 1))) h) A B s t := by
    intro m n N M
    set q := TopologicalSpace.denseSeq ℂ m
    have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_cases hz : z ∉ Metric.ball q (1 / ((n : ℝ) + 1)) ∧ w ∉ Metric.ball q (1 / ((n : ℝ) + 1))
    · have ha : OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ id S (ballWin q (1 / ((n : ℝ) + 1)))
          (discSheet z q N) := ⟨good hk, rfl, fits_plane hk, hid, hS, le_top,
            discSheet_over hρ hz.1 N⟩
      have hb : OnSheet (plaw (sd k)) k (.plane (sd k).r) (sd k) θ id T (ballWin q (1 / ((n : ℝ) + 1)))
          (discSheet w q M) := ⟨good hk, rfl, fits_plane hk, hid, hT, le_top,
            discSheet_over hρ hz.2 M⟩
      have h1 := h27 (plaw (sd k)) k (ballWin q (1 / ((n : ℝ) + 1))) (.plane (sd k).r)
        (.plane (sd k).r) (sd k) (sd k) (discSheet z q N) (discSheet w q M) θ θ id id S T hk hprob
        ha hb (fun _ => univ) (fun _ _ => ae_of_all _ fun _ => trivial)
      filter_upwards [h1] with h h1
      intro q' _ _ s t A B h2 h3 h4 h5
      have e1 : ∀ l : Sheet, l.field (ballWin q (1 / ((n : ℝ) + 1))) (sd k) (id h : PlaneField) =
          restrictField (ballWin q (1 / ((n : ℝ) + 1))) h := fun l => flow_field hk.1 l _ h
      have h6 := h1 ((e1 _).trans (e1 _).symm) 0 0 s t h2 h3 h4 h5
      exact (congrArg (fun H => LocalRule k (fun _ => univ) H A B s t) (e1 _)).mp h6
    · exact ae_of_all _ fun h h1 h2 => absurd ⟨h1, h2⟩ hz
  simp only [← ae_all_iff] at key
  filter_upwards [key, hS', hT', ae_ray hk hF θ z, ae_ray hk hF θ w] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy
    s t hfr
  have hst : ln F θ z h s = ln F θ w h t := by
    have e1 : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos s = ln F θ z h s := by
      rw [hi]; exact hx.pos_eq s
    have e2 : (Passage.fromRay ⊤ w (T h) (sd k) θ 0).pos t = ln F θ w h t := by
      rw [hj]; exact hy.pos_eq t
    rw [← e1, ← e2]; exact hfr.2.2
  -- a small disc around the contact point
  set v := ln F θ z h s with hv
  have hvz : v ≠ z := hx.ne_seed s
  have hvw : v ≠ w := by rw [hst]; exact hy.ne_seed t
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (dist v z) (dist v w) / 2 by
    have := dist_pos.2 hvz; have := dist_pos.2 hvw; positivity)
  have hρ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨q, hq, m, rfl⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ℂ) v _ hρ
  have hvq : v ∈ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := by
    rw [Metric.mem_ball, dist_comm]; exact hq
  have hfar : ∀ u : ℂ, 1 / ((n : ℝ) + 1) < dist v u / 2 →
      u ∉ Metric.ball (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1)) := fun u h2 h3 => by
    rw [Metric.mem_ball] at h3 hvq
    have := dist_triangle_right v u (TopologicalSpace.denseSeq ℂ m)
    linarith
  have hzb := hfar z (hn.trans_le (by linarith [min_le_left (dist v z) (dist v w)]))
  have hwb := hfar w (hn.trans_le (by linarith [min_le_right (dist v z) (dist v w)]))
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hpa : ∀ r, (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos r = ln F θ z h r := fun r => by
    rw [hi]; exact hx.pos_eq r
  have hpb : ∀ r, (Passage.fromRay ⊤ w (T h) (sd k) θ 0).pos r = ln F θ w h r := fun r => by
    rw [hj]; exact hy.pos_eq r
  have hmem : v ∈ points (ballWin (TopologicalSpace.denseSeq ℂ m) (1 / ((n : ℝ) + 1))) := by
    rw [ballWin, N25_2.points_ballWin]; exact hvq
  obtain ⟨N, hN⟩ := exists_marked hρ hzb hfx hsA
    (by rw [hfx.atPoint_eq (p := sd k) (θ := θ) (j := 0) hsA, hpa]; exact hmem) 0
  obtain ⟨M, hM⟩ := exists_marked hρ hwb hfy htA
    (by rw [hfy.atPoint_eq (p := sd k) (θ := θ) (j := 0) htA, hpb, ← hst]; exact hmem) 0
  exact ⟨_, _, h1 m n N M hzb hwb s t hfr (by rw [hpa]; exact hmem) hN hM⟩

/-- **The rule at fresh contacts, in positions.** -/
theorem ae_fresh_rule (h27 : Frozen27_5) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, Fr (ln F θ z h) s → Fr (ln F θ w h) t →
      ln F θ z h s = ln F θ w h t →
      CR (ln F θ z h) (ln F θ w h) s t ∧ (k ≤ 8/3 → Co (ln F θ z h) (ln F θ w h) s t) := by
  obtain ⟨S, -, hS, hS'⟩ := exists_ray_sample hk hF θ z
  obtain ⟨T, -, hT, hT'⟩ := exists_ray_sample hk hF θ w
  filter_upwards [ae_fresh_local h27 hk hF θ hS hS' hT hT', hS', hT', ae_ray hk hF θ z,
    ae_ray hk hF θ w] with h h1 ⟨i, hi⟩ ⟨j, hj⟩ hx hy s t hs ht hst
  have hfx := hx.fine i z
  have hfy := hy.fine j w
  rw [← hi] at hfx
  rw [← hj] at hfy
  have hsA : s ∈ N25_6Fin.Alive (around ⊤ z) (S h) := by rw [hi, hx.alive]; trivial
  have htA : t ∈ N25_6Fin.Alive (around ⊤ w) (T h) := by rw [hj, hy.alive]; trivial
  have hpa : ∀ r, (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos r = ln F θ z h r := fun r => by
    rw [hi]; exact hx.pos_eq r
  have hpb : ∀ r, (Passage.fromRay ⊤ w (T h) (sd k) θ 0).pos r = ln F θ w h r := fun r => by
    rw [hj]; exact hy.pos_eq r
  have hfr : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).freshAt
      (Passage.fromRay ⊤ w (T h) (sd k) θ 0) s t := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hi]; exact hx.fresh_iff.2 hs
    · rw [hj]; exact hy.fresh_iff.2 ht
    · rw [hpa, hpb]; exact hst
  obtain ⟨O, H, hrule⟩ := h1 s t hfr
  have hrz : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).raises (Passage.fromRay ⊤ w (T h) (sd k) θ 0) k 0 := by
    refine ⟨0, ?_⟩
    show (0 : ℝ) = (-θ * (sd k).σ - (0 : ℤ) * (sd k).r) - (-θ * (sd k).σ - (0 : ℤ) * (sd k).r) + (0 : ℤ) * period k
    push_cast; ring
  have e1 : (Passage.fromRay ⊤ z (S h) (sd k) θ 0).pos = ln F θ z h := funext hpa
  have e2 : (Passage.fromRay ⊤ w (T h) (sd k) θ 0).pos = ln F θ w h := funext hpb
  constructor
  · have := cr_of_rule hfx.isPath hfy.isPath hsA htA hrz hrule
    rwa [e1, e2] at this
  · intro hk'
    have := co_of_rule hk hk' hfx.isPath hfy.isPath hsA htA rfl hrule
    rwa [e1, e2] at this

end IGBlueprint.Lib.N28_4Fin
