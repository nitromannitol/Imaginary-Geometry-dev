import IGBlueprint.Lib.PrintedP5JumpLine
import IGBlueprint.Lib.PrintedP5A4Local
import IGBlueprint.Lib.PrintedP5A4Joint

/-!
# IG IV, Theorem 1.7: the stopped rays of almost every field

For every label the stopped ray is a local set with a mean (`seed_ray_local`). The labels are countable. So for almost every
field the means of all stopped rays have at their banks the values of the plane rays, and two of them have the same values
at common banks (`exists_samples`).

`RayBanks` is the statement on the values of one mean at its banks, a named hypothesis here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {b : Background}

/-- The mean of a stopped ray has at the banks of the ray the values of the plane ray, on one lift. -/
def RayBanks (b : Background) (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (F : WPField (sd p.q).r → PlaneRay) : Prop :=
  ∀ (φ : ℝ) (w : ℂ) (i : ℕ) (q : ℚ × ℚ) (ρ : ℚ) (N : ℤ), (cl q ρ N).ok b.U →
    sk w i ∈ points (TravelDisk.inside ⟨ratC q, ρ⟩) → ∀ (o : Option ℝ) (C : Fld b.U → Curve),
    (∀ᵐ h ∂b.law, Follows hk hG F φ w i q ρ N o h (C h)) → ∀ M : Fld b.U → Fld b.U,
    LocalRecord b C (fun h => win (points b.U \ (C h).finiteTrace)) M →
    ∀ᵐ h ∂b.law, ∀ g : PlaneField, Gd hk hG F φ w g → Gr F φ w g → Fits p.q p h (cl q ρ N) g →
      let e := ray F φ (sk w i) g
      let T := seedStop q ρ (sk w i) o e
      e.hasBanks (sd p.q) T ∧ ∃ j : ℤ, ∀ (f : ℂ → ℂ) (R : ℝ), N30_4Fin.Chart f R →
        (∀ y ∈ Ioo (-R) R, f (y : ℂ) ∈ (C h).finiteTrace) →
        MapsTo f (halfDisk R) (points b.U \ (C h).finiteTrace) → ∀ y ∈ Ioo (-R) R,
          Tendsto (fun x => hvalue (M h) (f x) -
              (e.mean (sd p.q) T (f x - sk w i) - φ * (sd p.q).σ - (cl q ρ N).sh.insertion p (f x) +
                j * (sd p.q).r))
            (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0)

/-- The stopped ray of the label `α`, with its window and its mean, as a function of the field. -/
structure RayRecord (b : Background) (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ) (α : Lbl) (C : Fld b.U → Curve) (M : Fld b.U → Fld b.U) :
    Prop where
  meas : Measurable C
  follows : ∀ᵐ h ∂b.law, Follows hk hG F φ w α.i α.q α.ρ α.n (some (α.o : ℝ)) h (C h)
  facts : ∀ᵐ h ∂b.law, IsCompact (C h).finiteTrace ∧ IsConnected (C h).finiteTrace ∧
    (C h).finiteTrace ⊆ points b.U ∧ b.allowed (win (points b.U \ (C h).finiteTrace))
  contain : Containment b b.law id fun h => win (points b.U \ (C h).finiteTrace)
  record : LocalRecord b C (fun h => win (points b.U \ (C h).finiteTrace)) M

theorem Lbl.good.ball_sub {α : Lbl} {w : ℂ} {U : Window} (h : α.good w U) :
    Metric.closedBall (ratC α.q) (α.ρ : ℝ) ⊆ points U := fun x hx => by
  have hz : sk w α.i ∈ Metric.ball (ratC α.q) (α.ρ : ℝ) := by
    have h1 : sk w α.i ∈ points (ballWin (ratC α.q) (α.ρ : ℝ)) := h.2
    rwa [N28_2Fin.points_ball] at h1
  have hρ : 0 < (α.ρ : ℝ) := Metric.pos_of_mem_ball hz
  have h2 : (α.ρ : ℝ) < ((2 * α.ρ : ℚ) : ℝ) := by push_cast; linarith
  exact (h.1.2 (Metric.closedBall_subset_closedBall h2.le hx)).1

theorem points_off {U : Window} {S : Set ℂ} (hS : IsCompact S) : points (win (points U \ S)) = points U \ S :=
  (U.isOpen.sdiff hS.isClosed).interior_eq

/-- Every stopped ray has its record. -/
theorem exists_rayRecord (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) (α : Lbl) (hα : α.good w b.U) :
    ∃ C M, RayRecord b p hk hG F φ w α C M := by
  obtain ⟨C, h1, h2, h3, h4, M, h5⟩ := seed_ray_local hb hp hk hG hF φ w α.i α.q α.ρ α.n hα.1 hα.2 (some (α.o : ℝ))
  exact ⟨C, M, h1, h2, h3.mono fun h hh => ⟨hh.1, hh.2.1, hh.2.2.1.trans hα.ball_sub, hh.2.2.2⟩, h4, h5⟩

/-- **The stopped rays of almost every field.** -/
theorem exists_samples (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hF : PlaneVersion (sd p.q) F) (h3 : RayBanks b p hk hG F) (φ : ℝ) (w : ℂ) :
    ∃ (C : Lbl → Fld b.U → Curve) (M : Lbl → Fld b.U → Fld b.U),
      (∀ α : Lbl, α.good w b.U → RayRecord b p hk hG F φ w α (C α) (M α)) ∧
      ∀ᵐ h ∂b.law, Sample hk hG F φ w h (fun α => (C α h).finiteTrace) fun α => hvalue (M α h) := by
  have h1 : ∀ α : Lbl, ∃ C M, α.good w b.U → RayRecord b p hk hG F φ w α C M := fun α => by
    by_cases hα : α.good w b.U
    · obtain ⟨C, M, h⟩ := exists_rayRecord hb hp hk hG hF φ w α hα
      exact ⟨C, M, fun _ => h⟩
    · exact ⟨fun _ => Curve.const pole, id, fun h => absurd h hα⟩
  choose C M hs using h1
  refine ⟨C, M, hs, ?_⟩
  have a1 : ∀ᵐ h ∂b.law, ∀ α : Lbl, α.good w b.U →
      Follows hk hG F φ w α.i α.q α.ρ α.n (some (α.o : ℝ)) h (C α h) :=
    ae_all_iff.2 fun α => eventually_imp_distrib_left.2 fun hα => (hs α hα).follows
  have a2 := ae_all_iff.2 fun α : Lbl => eventually_imp_distrib_left.2 fun hα : α.good w b.U =>
    h3 φ w α.i α.q α.ρ α.n hα.1 hα.2 (some (α.o : ℝ)) (C α) (hs α hα).follows (M α) (hs α hα).record
  have wall : ∀ α : Lbl, α.good w b.U → ∀ᵐ h ∂b.law, b.allowed (win (points b.U \ (C α h).finiteTrace)) ∧
      IsCompact (b.wall (win (points b.U \ (C α h).finiteTrace))) ∧
      IsConnected (b.wall (win (points b.U \ (C α h).finiteTrace))) := fun α hα =>
    (hs α hα).facts.mono fun h hh => by
      rw [N25_1.wall_win_sdiff hh.1.isClosed hh.2.2.1]
      exact ⟨hh.2.2.2, hh.1, hh.2.1⟩
  have a3 : ∀ᵐ h ∂b.law, ∀ α : Lbl, α.good w b.U → IsCompact (C α h).finiteTrace ∧ (C α h).finiteTrace ⊆ points b.U :=
    ae_all_iff.2 fun α => eventually_imp_distrib_left.2 fun hα =>
      (hs α hα).facts.mono fun h hh => ⟨hh.1, hh.2.2.1⟩
  have a4 := ae_all_iff.2 fun α : Lbl => ae_all_iff.2 fun β : Lbl =>
    eventually_imp_distrib_left.2 fun hα : α.good w b.U => eventually_imp_distrib_left.2 fun hβ : β.good w b.U =>
      common_bank hb hp hk (hs α hα).record (hs β hβ).record (wall α hα) (wall β hβ) (hs α hα).contain (hs β hβ).contain
  filter_upwards [a1, a2, a3, a4] with h b1 b2 b3 b4
  refine ⟨fun α hα g h1 h2 h3 => congrArg Curve.finiteTrace (b1 α hα g h1 h2 h3), fun α hα g h1 h2 h3 => ?_,
    fun α β hα hβ f R hf h1 h2 => ?_⟩
  · obtain ⟨-, j, hj⟩ := b2 α hα g h1 h2 h3
    exact ⟨j, hj⟩
  · have e1 := N25_1.wall_win_sdiff (b := b) (b3 α hα).1.isClosed (b3 α hα).2
    have e2 := N25_1.wall_win_sdiff (b := b) (b3 β hβ).1.isClosed (b3 β hβ).2
    refine b4 α β hα hβ f R hf (fun y hy => ?_) fun z hz => ?_
    · rw [e1, e2]
      exact h1 y hy
    · rw [points_off (b3 α hα).1, points_off (b3 β hβ).1]
      exact h2 hz

end IGBlueprint.PrintedP5
