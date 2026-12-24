import IGBlueprint.Lib.N11_4ShjDed
import IGBlueprint.Lib.N11_4ShjLaw
import IGBlueprint.Lib.N11_4ShjOrd

/-! # Node 11.4, the middle of a walk: `DedStep` and `FollowStep`

`dedStep`: the dead points of the flank are those at which the wall of the pass is not positive (`ded_fp`). `followStep`: between two strokes the walk follows the
flank. The clauses `free` and `aft` come from `ae_along`, `box` holds for every walk, `ord` is `stroke_ord`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shj
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (Stroke)
open IGBlueprint.Lib.N11_4Sdg (sd)
open IGBlueprint.Lib.N11_4Sdj (Geo)
open IGBlueprint.Lib.N11_4Shb

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {n : ℕ} {B Dm : ℝ} {c : Curve}

/-- **`DedStep`.** -/
theorem dedStep (i : Bool) (k : ℝ) (p : Profile) : DedStep i k p := fun _ _ _ _ _ =>
  Eventually.of_forall fun _ _ _ _ _ _ _ _ => ⟨(), 0, fun _ _ _ _ T _ _ _ _ S _ hr => ded_fp T.hp S.bef S.mid.1 S.bd hr⟩

theorem box_pre (G : Geo Φ) (c : Curve) : (way (Φ.front c) (Curve.const (Φ.front c).1.finish)).Prefix c := by
  obtain ⟨s1, s2⟩ := rest_start (Φ := Φ) c
  rw [way_eq G, (front_path G c).2]
  have h := join_pre (p := Φ.path c) (b := c.after (Φ.path c)) (s1.trans (const_start _).symm) (const_pre _)
  rw [s2, ← s1] at h
  exact h

/-- After the gate of an end without a box. -/
theorem free_go (T : N11_4Sch.Site Φ Dm) (S : Spot Φ n B x y w φ) (hb : ¬Boxed Φ.i Φ.a Φ.u) (a : Along (sd Φ) w φ c) {r₀ r₁ : ℝ} (h00 : 0 ≤ r₀)
    (hW : fp (sd Φ) φ r₀ ∈ Φ.W Φ.a) (hf : ∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) (h : Stop Φ w φ r₀ r₁) :
    (way (Φ.front c) (leg (sd Φ) φ r₀ r₁)).Prefix c := by
  have hx := S.mid.1
  have b := S.bd.bed
  have cφ := (lane_of hx b).chart.2
  have h0 : 0 < r₀ := lt_of_le_of_ne h00 fun e => N11_4Shd.end_off T.geo (by rw [← N11_4Shd.fp_zero b, e]; exact hW)
  obtain ⟨l1, l2, -⟩ := leg_facts (sd Φ) cφ 0 r₀
  have e0 : c.start = fp (sd Φ) φ 0 := a.start.trans (by unfold fp; rw [mul_zero, N7_3Fin.realPt_zero])
  have h1 := a.go (Curve.const c.start) 0 r₀ (const_pre c) ((const_finish _).trans e0) le_rfl h00 (dead_start T S.bef hx S.bd hb h0 hW hf)
  rw [e0, ← l1, N7_4Fin.const_join_all] at h1
  have dep := N11_4Shd.leg_dep T S.bef hx b hb h0 hW hf
  have e1 : Φ.path c = leg (sd Φ) φ 0 r₀ := (path_ext T.geo h1 dep.hit).trans (N11_4Shd.leg_path T.geo b cφ h0 hW hf)
  rw [way_eq T.geo]
  exact a.go _ r₀ r₁ (thr_pre c _) (by rw [e1, l2]) h00 h.le fun q hq hq' => (h.first q hq hq').1

/-- After a stroke. -/
theorem after_go (T : N11_4Sch.Site Φ Dm) (S : Spot Φ n B x y w φ) (a : Along (sd Φ) w φ c) {u : Curve × Curve} {m σ : Curve} {z : N11_4Sdm.Pt} {r₀ r₁ : ℝ}
    (hl : Live Φ w φ x y u m z) (hs : Stroke Φ z σ) (hp : (way u (m.join σ)).Prefix c) (h0 : 0 ≤ r₀) (e : fp (sd Φ) φ r₀ = σ.finish) (h : Stop Φ w φ r₀ r₁) :
    (way u ((m.join σ).join (leg (sd Φ) φ r₀ r₁))).Prefix c := by
  have b := S.bd.bed
  obtain ⟨l1, -, -⟩ := leg_facts (sd Φ) (lane_of S.mid.1 b).chart.2 r₀ r₁
  have j1 : m.finish = σ.start := (stroke_cut' T b hl hs).start.symm
  have j2 : (u.2.join u.1).finish = (m.join σ).start := by
    have h1 := front_path T.geo (way u m)
    rw [hl.way.front] at h1
    rw [h1.1, ← h1.2, join_start j1, hl.link]
  have j3 : (m.join σ).finish = (leg (sd Φ) φ r₀ r₁).start := (join_finish j1).trans (e.symm.trans l1.symm)
  have h1 := a.go _ r₀ r₁ hp ((join_finish j2).trans ((join_finish j1).trans e.symm)) h0 h.le fun q hq hq' => (h.first q hq hq').1
  have e2 : way u ((m.join σ).join (leg (sd Φ) φ r₀ r₁)) = (way u (m.join σ)).join (leg (sd Φ) φ r₀ r₁) := (N8_2Arc.join_assoc j2 j3).symm
  rwa [e2]

/-- One environment. -/
theorem follows_of (T : N11_4Sch.Site Φ Dm) (S : Spot Φ n B x y w φ) : Follows Φ x y w φ := by
  have L := lane_of S.mid.1 S.bd.bed
  have al : ∀ᵐ c ∂wlk Φ w φ, Along (sd Φ) w φ c := ae_along T.hk S.bd.bed.valid L.chart.2 L.inj
  exact ⟨fun _ => Eventually.of_forall fun c _ => box_pre T.geo c, fun hb => al.mono fun c a _ r₀ r₁ h0 hW hf h => free_go T S hb a h0 hW hf h,
    al.mono fun c a u m z σ r₀ r₁ hl hs hp _ h0 e h => after_go T S a hl hs hp h0 e h,
    fun u m z σ r r₀ hl hμ hs _ hr h0 hr₀ => stroke_ord T S.mid.1 S.bd.bed hl hμ hs hr h0 hr₀⟩

/-- **`FollowStep`.** -/
theorem followStep (i : Bool) (k : ℝ) (p : Profile) : FollowStep i k p := fun _ _ _ _ _ =>
  Eventually.of_forall fun _ _ _ _ _ _ _ _ => ⟨(), 0, fun _ _ _ _ T _ _ _ _ S => follows_of T S⟩

end IGBlueprint.Lib.N11_4Shj
