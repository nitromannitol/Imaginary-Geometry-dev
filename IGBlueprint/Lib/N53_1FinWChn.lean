import IGBlueprint.Lib.N29_13FinFam
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 53.1, landing of the arms: ordinary rays of several angles in one disc

`exists_chain`: over one space the conic field and, for finitely many pairs (label, angle), an ordinary family in the disc of the label.
`cast_sheet`: the conic ray in the joint situation may have any angle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin

variable {p : Seed} {S : ℝ → PlaneField → Ray}

/-- Finitely many labels with angles over one space which carries the conic field. -/
theorem exists_chain (hp : p.good) (hk : p.q < 4) {Φ : WPField p.r → PlaneRay}
    (hS : ∀ α, Smp p Φ α (S α)) (s : Finset (Lab × ℝ)) :
    (∀ i ∈ s, i.1.ok ⊤) → ∃ (W : Type) (_ : MeasurableSpace W) (J : Measure W) (X : W → PlaneField)
      (Y : ∀ i : Lab × ℝ, W → Std (wd i.1)), IsProbabilityMeasure J ∧ Measurable X ∧ J.map X = plaw p ∧
      (∀ q : W → Prop, (∀ᵐ e ∂J, q e) → ∀ᵐ H ∂plaw p, ∃ e, X e = H ∧ q e) ∧
      ∀ i ∈ s, Over p S i.2 J X i.1 (Y i) := by
  classical
  have hprob := isProb_plaw hp
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have : ∀ i : Lab × ℝ, Nonempty (Std (wd i.1)) := fun i => inferInstance
    exact ⟨PlaneField, inferInstance, plaw p, id, fun i _ => Classical.arbitrary _, hprob, measurable_id,
      Measure.map_id, fun q hq => hq.mono fun H h => ⟨H, rfl, h⟩, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s his ih =>
    intro hok
    obtain ⟨W, mW, J, X, Y, h1, h2, h3, h4, h5⟩ := ih fun M hM => hok M (Finset.mem_insert_of_mem hM)
    obtain ⟨L, φ⟩ := i
    have hL : L.ok ⊤ := hok _ (Finset.mem_insert_self (L, φ) s)
    obtain ⟨g1, g2, g3⟩ := disc_facts (q := ratC L.q) (rad_pos hL)
    have h0 : (0 : ℂ) ∉ Metric.ball (ratC L.q) (rad L) := fun h0 =>
      ((rad_spec hL).2 (Metric.ball_subset_closedBall h0)).2 rfl
    have hid : HasLawOn (plaw p) (id : PlaneField → PlaneField) (Background.plane p.r).law :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hos : OnSheet (plaw p) p.q (.plane p.r) p 0 id (S 0) L.win L.sh :=
      ⟨hp, rfl, fits_conic hp, hid, (hS 0).sample, le_top, hL.over⟩
    obtain ⟨Λ, J', C, hJ, hback, hΛ⟩ := exists_cast N22_1Fin.n22_1_of (Ω := PlaneField) (P := plaw p)
      (b := .plane p.r) (h := id) (γ := S 0) hk hos (discSheet_over (rad_pos hL) h0 L.N) g1 g2 g3 le_top hL.ne
      (inside_wd hL) (zs_mem hL) φ h2 h3
    have hJ' : IsProbabilityMeasure J' := C.prob
    refine ⟨W × Std (wd L), Prod.instMeasurableSpace, J', fun e => X e.1,
      Function.update (fun M e => Y M e.1) (L, φ) Prod.snd, hJ', h2.comp measurable_fst, C.lX, fun q hq => ?_,
      fun M hM => ?_⟩
    · filter_upwards [h4 _ (hback q hq)] with H ⟨x, hx, y, hy⟩ using ⟨(x, y), hx, hy⟩
    · by_cases hML : M = (L, φ)
      · subst hML
        rw [Function.update_self]
        exact ⟨Λ, C, hΛ⟩
      · rw [Function.update_of_ne hML]
        obtain ⟨Λ', C', hΛ'⟩ := h5 M ((Finset.mem_insert.1 hM).resolve_left hML)
        exact ⟨Λ', Cast.comp (J' := J') C' measurable_fst hJ, hΛ'⟩

theorem persist_all {k : ℝ} (hk : flowing k) : Persistence k :=
  N28_2Closing.persistence_open hk (N28_2Proof.cone_land hk) (N28_2P9.gate_ahead hk)

theorem zs_dense {L : Lab} (h : L.ok ⊤) : denseList (wd L) (zs L) := by
  refine ⟨range_subset_iff.2 (zs_mem h), fun x hx => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨η, hη, h1⟩ := Metric.isOpen_iff.1 (wd L).isOpen x hx
  obtain ⟨n, hn⟩ := rs_dense.exists_dist_lt x (lt_min hε hη)
  have h2 : rs n ∈ points (wd L) := h1 (by rw [Metric.mem_ball, dist_comm]; exact hn.trans_le (min_le_right _ _))
  exact ⟨_, ⟨n, rfl⟩, by rw [zs_eq h2]; exact hn.trans_le (min_le_left _ _)⟩

/-- The sheet of another conic ray. -/
theorem cast_sheet (hp : p.good) {Φ : WPField p.r → PlaneRay} (hS : ∀ α, Smp p Φ α (S α)) (α : ℝ)
    {L : Lab} (hL : L.ok ⊤) {W : Type} [MeasurableSpace W] {J : Measure W} {X : W → PlaneField} {Λ : Measure (Std (wd L))}
    {Y : W → Std (wd L)} {φ : ℝ}
    (C : Cast J (plaw p) Λ X Y p.q (.plane p.r) p 0 id (S 0) L.win L.sh (wd L) (zs L) φ Prod.fst raysOf) :
    Cast J (plaw p) Λ X Y p.q (.plane p.r) p α id (S α) L.win L.sh (wd L) (zs L) φ Prod.fst raysOf := by
  have hprob := isProb_plaw hp
  have hid : HasLawOn (plaw p) (id : PlaneField → PlaneField) (Background.plane p.r).law :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨C.prob, C.mX, C.mY, C.lX, C.lY, ⟨hp, rfl, fits_conic hp, hid, (hS α).sample, le_top, hL.over⟩, C.fam, C.mg, C.mδ,
    C.field, C.le, C.dom, C.law⟩

end IGBlueprint.Lib.N53_1Fin
