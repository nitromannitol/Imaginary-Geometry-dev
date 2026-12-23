import IGBlueprint.Lib.N40_3FinDefs
import IGBlueprint.Lib.N40_3FinTop
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.Lib.N29_12Fin
import IGBlueprint.Lib.N29_1MoveField

/-!
# Node 40.3: the walls and the contact rule

`exists_walls`: one measurable family of conic rays which are the origin rays of almost every field. `base_part`: a plan
without changes is confined (29.2 for the angles `π/2, θ` and `θ, 3π/2`). `wall_rule`: every strand of an angle strictly
between the walls obeys the contact rule with both walls (29.12, `N29_12Fin.ae_rule`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (planeVersion_spec originRay_spec sector_q_lt)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {p : Seed}

/-- The logarithm of the origin ray of angle `α`, as a line of the picture. -/
def wl (p : Seed) (α : ℝ) (h : PlaneField) : ℝ → ℂ := (sheets p α (originRay p α h).sequence 0).pos

theorem of_plaw (hp : p.good) {Q : PlaneField → Prop} (h : ∀ᵐ g ∂plaw p, Q g) : ∀ᵐ h ∂wpField p.r, Q h.rep := by
  unfold plaw at h
  rw [N28_3.plane_background_law hp] at h
  exact ae_of_ae_map (N21_2.measurable_rep (N21_2.seed_r_pos hp)).aemeasurable h

/-- **A measurable sample of the origin ray.** -/
theorem exists_wall (hp : p.good) (hk : p.q < 4) (α : ℝ) :
    ∃ S, Smp p (planeVersion p) α S ∧ ∀ᵐ h ∂wpField p.r, S h.rep = (originRay p α h.rep).sequence := by
  have hΦ := planeVersion_spec hp hk
  obtain ⟨S, h1, h2, h3⟩ := exists_sample hp hΦ 0 α
  refine ⟨S, ⟨h1, h2, ?_⟩, ?_⟩
  · have hc := ae_read hp hΦ 0 (α * p.σ)
      (Q := fun y => ∃ i : ℤ, (y.1.addIndex i).aligned p y.2.rep) (ae_entrance_aligned hp)
    have hr := r_pos hp
    filter_upwards [h3, hc, ae_con hp hk hΦ α] with h h4 ⟨i, h5⟩ hn
    set H := moveField (⊤ : Window) 0 (α * p.σ) h with hH
    set m := ⌊H (unitTest ⊤) / p.r⌋
    have hrep : shift (nf p.r 0 (α * p.σ) h).rep ((m : ℝ) * p.r) = H := by
      change shift (reduceField p.r H).rep ((m : ℝ) * p.r) = H
      rw [N21_2.rep_reduce hr, N21_2.canon, N25_2Pin.shift_shift]
      have hm : ((-m : ℤ) : ℝ) * p.r + (m : ℝ) * p.r = 0 := by push_cast; ring
      rw [hm, N25_2Pin.shift_zero]
    have hal := N29_1.aligned_add_int
      (N24_5Ray.atTip_of_generated (fun T => (hn.full.can.2 T).1) 0).1 h5 m
    change ((con (planeVersion p) α h).addIndex (i + m)).aligned _
      (shift (nf p.r 0 (α * p.σ) h).rep ((m : ℝ) * p.r)) at hal
    rw [hrep] at hal
    exact ⟨i + m, h4 _ hal⟩
  · filter_upwards [of_plaw hp h3, (originRay_spec hp hk α).2] with h h4 h5
    rw [N29_1.moveField_plane_zero, show nf p.r 0 (α * p.σ) h.rep = reduceField p.r (shift h.rep (α * p.σ)) from
      congrArg (reduceField p.r) (N29_1.moveField_plane_zero _ _)] at h4
    exact h4 _ h5

/-- The facts about the lines of the origin rays. -/
theorem ae_wl (hp : p.good) (hk : p.q < 4) {S : ℝ → PlaneField → Ray}
    (hS : ∀ α, Smp p (planeVersion p) α (S α) ∧ ∀ᵐ h ∂wpField p.r, S α h.rep = (originRay p α h.rep).sequence) (α : ℝ) :
    ∀ᵐ h ∂wpField p.r, wl p α h.rep = lf p S h.rep α 0 ∧ ProperLine (wl p α h.rep) := by
  have hΦ := planeVersion_spec hp hk
  filter_upwards [(hS α).2, of_plaw hp (hS α).1.seq, of_plaw hp (ae_con hp hk hΦ α)] with h h1 ⟨j, h2⟩ h3
  have e : wl p α h.rep = lf p S h.rep α 0 := by
    unfold wl lf sheets; rw [h1]
  exact ⟨e, by rw [e, lf_eq h3 h2]; exact properLine h3 _⟩

theorem sigma_facts {K : ℝ} (hp : p.sector K) : 0 < p.σ ∧ π * p.σ ≤ p.r := by
  have h1 := σ_pos hp.2.2.1 (sector_q_lt hp)
  refine ⟨h1, ?_⟩
  have h2 : period p.q = 2 * π * p.σ := rfl
  have := hp.2.2.2
  rw [h2] at this; linarith

/-- **Two origin rays of close angles are ordered.** -/
theorem ae_order (hp : p.good) (hk : p.q < 4) {α β : ℝ} (hαβ : β - α ∈ Ioo 0 (p.r / p.σ)) :
    ∀ᵐ h ∂wpField p.r, downSet (wl p α h.rep) ⊆ downSet (wl p β h.rep) := by
  choose S hS using fun α => exists_wall hp hk α
  filter_upwards [of_plaw hp (ae_pair (N29_2Closed.n29_2_of @frozen27_5 @N28_2Proof.n28_2) hp hk (planeVersion_spec hp hk)
    (fun α => (hS α).1) hαβ), ae_wl hp hk hS α, ae_wl hp hk hS β] with h h1 h2 h3
  rw [h2.1, h3.1]
  exact (h1 0).1

/-- The path `x` is in the closed band between the walls. -/
def Band (p : Seed) (h : PlaneField) (x : ℂ) : Prop :=
  x ∈ closure (upSet (wl p (π/2) h)) ∧ x ∈ closure (downSet (wl p (3*π/2) h))

/-- **A plan without changes is confined.** -/
theorem base_part {K : ℝ} (hp : p.sector K) {θ : ℝ} (hθ : θ ∈ strictAngles) :
    ∀ᵐ h ∂wpField p.r, ∀ t, Band p h.rep (wl p θ h.rep t) := by
  have hk := sector_q_lt hp
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ p.r / p.σ := (le_div_iff₀ hσ).2 hr
  have hg := hp.2.2.1
  obtain ⟨h1, h2⟩ := hθ
  choose S hS using fun α => exists_wall hg hk α
  filter_upwards [ae_order hg hk (α := π/2) (β := θ) ⟨by linarith, by linarith⟩,
    ae_order hg hk (α := θ) (β := 3*π/2) ⟨by linarith, by linarith⟩, ae_wl hg hk hS (π/2), ae_wl hg hk hS θ]
    with h a1 a2 a3 a4 t
  have h3 := a4.2.subset_closure_sides ⟨t, rfl⟩
  exact ⟨closure_mono (up_sub a3.2 a4.2 a1) h3.1, closure_mono a2 h3.2⟩

/-- The contact rule of a path at the time `t` with both walls, for a path of angle `φ`. -/
def Rules (p : Seed) (h : PlaneField) (φ : ℝ) (x : ℝ → ℂ) (t : ℝ) : Prop :=
  (∀ s, wl p (π/2) h s = x t → NR p.q ((π/2 - φ) * p.σ) (ex (wl p (π/2) h)) (ex x) s t) ∧
    ∀ s, wl p (3*π/2) h s = x t → NR p.q ((3*π/2 - φ) * p.σ) (ex (wl p (3*π/2) h)) (ex x) s t

theorem diff_facts {K : ℝ} (hp : p.sector K) {φ : ℝ} (hφ : φ ∈ strictAngles) :
    (-π * chi p.q < (π/2 - φ) * p.σ ∧ (π/2 - φ) * p.σ < 0) ∧
      0 < (3*π/2 - φ) * p.σ ∧ (3*π/2 - φ) * p.σ < π * chi p.q := by
  have hσ := (sigma_facts hp).1
  obtain ⟨h1, h2⟩ := hφ
  have e : chi p.q = p.σ := rfl
  rw [e]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- **Strands obey the contact rule with the walls.** -/
theorem wall_rule {K : ℝ} (hp : p.sector K) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    {F : WPField (sd p.q).r → PlaneRay} (hF : PlaneVersion (sd p.q) F) (w : ℂ) {φ : ℝ} (hφ : φ ∈ strictAngles) :
    ∀ᵐ h ∂wpField p.r, ∀ (x : ℝ → ℂ) (t : ℝ), Fl (U := ⊤) hk hG F φ w p h.rep x t → Rules p h.rep φ x t := by
  have hg := hp.2.2.1
  have hq := sector_q_lt hp
  choose S hS using fun α => exists_wall hg hq α
  have hr := fun α => of_plaw hg (ae_rule frozen27_3 frozen27_5 @N28_2Proof.n28_2 hg hk hG hF (planeVersion_spec hg hq)
    (fun α => (hS α).1) φ w α 0)
  have hχ : 0 < chi p.q := (sigma_facts hp).1
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := diff_facts hp hφ
  filter_upwards [hr (π/2), hr (3*π/2), ae_wl hg hq hS (π/2), ae_wl hg hq hS (3*π/2)] with h a1 a2 a3 a4 x t hx
  constructor
  · intro s hs
    rw [a3.1] at hs ⊢
    have h1 := a1 x t hx s hs
    rw [show π/2 * p.σ + (0 : ℤ) * p.r - φ * p.σ = (π/2 - φ) * p.σ by push_cast; ring] at h1
    exact h1.2 (not_multiple hχ d2.ne (by rw [abs_of_neg d2]; linarith))
  · intro s hs
    rw [a4.1] at hs ⊢
    have h1 := a2 x t hx s hs
    rw [show 3*π/2 * p.σ + (0 : ℤ) * p.r - φ * p.σ = (3*π/2 - φ) * p.σ by push_cast; ring] at h1
    exact h1.2 (not_multiple hχ d3.ne' (by rw [abs_of_pos d3]; linarith))

end IGBlueprint.Lib.N40_3Fin
