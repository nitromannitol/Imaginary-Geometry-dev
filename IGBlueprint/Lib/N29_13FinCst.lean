import IGBlueprint.Lib.N29_12FinRuleC
import IGBlueprint.Lib.N28_2FinTwo

/-!
# Node 29.13: ordinary rays with exact heights over finitely many discs

`exists_chain`: over the conic plane field there is, for every finite set of labels, one space which carries
for each label a proper field with its ordinary rays, equal to the conic field on the sheet of the label.
`helpers_rule'`: the frozen 27.5 for two such rays of two discs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

/-- **The rule for two ordinary rays of two proper fields.** -/
theorem helpers_rule' (h275 : N28_4Fin.Frozen27_5) {W S₀ S₁ : Type} [MeasurableSpace W] [MeasurableSpace S₀]
    [MeasurableSpace S₁] {J : Measure W} [IsProbabilityMeasure J] {Λ₀ : Measure S₀}
    {Λ₁ : Measure S₁} {Y₀ : W → S₀} {Y₁ : W → S₁} (m₀ : Measurable Y₀) (m₁ : Measurable Y₁)
    (a₀ : J.map Y₀ ≪ Λ₀) (a₁ : J.map Y₁ ≪ Λ₁) {k : ℝ} {V V' : Window} {z₀ z₁ : ℕ → ℂ} {φ : ℝ}
    {g₀ : S₀ → Fld V} {g₁ : S₁ → Fld V'} {δ₀ : S₀ → ℕ → Ray} {δ₁ : S₁ → ℕ → Ray}
    (f₀ : OrdinaryFamily (.proper V 0) k Λ₀ z₀ (fun _ => φ) g₀ δ₀)
    (f₁ : OrdinaryFamily (.proper V' 0) k Λ₁ z₁ (fun _ => φ) g₁ δ₁)
    {B : Window} (hB : B ≤ V) (hB' : B ≤ V') {j₀ j₁ : Sheet}
    {i₀ i₁ : ℕ} (e₀ : j₀.z = z₀ i₀) (e₁ : j₁.z = z₁ i₁) (o₀ : j₀.over B) (o₁ : j₁.over B) :
    ∀ᵐ w ∂J, restrictField B (g₀ (Y₀ w)) = restrictField B (g₁ (Y₁ w)) → ∀ s t : ℝ,
      (Passage.fromRay V (z₀ i₀) (δ₀ (Y₀ w) i₀) (.flow k 0 0) φ 0).freshAt
        (Passage.fromRay V' (z₁ i₁) (δ₁ (Y₁ w) i₁) (.flow k 0 0) φ 0) s t →
      (Passage.fromRay V (z₀ i₀) (δ₀ (Y₀ w) i₀) (.flow k 0 0) φ 0).pos s ∈ points B →
      j₀.marked V (δ₀ (Y₀ w) i₀) s 0 → j₁.marked V' (δ₁ (Y₁ w) i₁) t 0 →
        LocalRule k (fun _ => univ) (restrictField B (g₀ (Y₀ w)))
          (Passage.fromRay V (z₀ i₀) (δ₀ (Y₀ w) i₀) (.flow k 0 0) φ 0)
          (Passage.fromRay V' (z₁ i₁) (δ₁ (Y₁ w) i₁) (.flow k 0 0) φ 0) s t := by
  have hP₀ : IsProbabilityMeasure Λ₀ := f₀.2.2.1
  have hP₁ : IsProbabilityMeasure Λ₁ := f₁.2.2.1
  have hm : Measurable fun w => (Y₀ w, Y₁ w) := m₀.prodMk m₁
  refine ae_of_ae_map (p := fun e : S₀ × S₁ => restrictField B (g₀ e.1) = restrictField B (g₁ e.2) →
    ∀ s t : ℝ, (Passage.fromRay V (z₀ i₀) (δ₀ e.1 i₀) (.flow k 0 0) φ 0).freshAt
        (Passage.fromRay V' (z₁ i₁) (δ₁ e.2 i₁) (.flow k 0 0) φ 0) s t →
      (Passage.fromRay V (z₀ i₀) (δ₀ e.1 i₀) (.flow k 0 0) φ 0).pos s ∈ points B →
      j₀.marked V (δ₀ e.1 i₀) s 0 → j₁.marked V' (δ₁ e.2 i₁) t 0 →
        LocalRule k (fun _ => univ) (restrictField B (g₀ e.1))
          (Passage.fromRay V (z₀ i₀) (δ₀ e.1 i₀) (.flow k 0 0) φ 0)
          (Passage.fromRay V' (z₁ i₁) (δ₁ e.2 i₁) (.flow k 0 0) φ 0) s t) hm.aemeasurable
    (ae_of_couplings Λ₀ Λ₁ _ ?_ ?_ fun Q hQ q0 q1 => ?_)
  · rw [Measure.map_map measurable_fst hm]; exact a₀
  · rw [Measure.map_map measurable_snd hm]; exact a₁
  · have hg := N26_1Fin.flow_good k f₀.1
    have s₀ : OnSheet Q k (.proper V 0) (.flow k 0 0) φ (fun e => g₀ e.1) (fun e => δ₀ e.1 i₀) B j₀ :=
      ⟨hg, rfl, f₀.2.1, hasLawOn_comp measurable_fst q0 f₀.2.2.2.1,
        by rw [e₀]; exact raySample_comp measurable_fst q0 (f₀.2.2.2.2.1 i₀), hB, o₀⟩
    have s₁ : OnSheet Q k (.proper V' 0) (.flow k 0 0) φ (fun e => g₁ e.2) (fun e => δ₁ e.2 i₁) B j₁ :=
      ⟨hg, rfl, f₁.2.1, hasLawOn_comp measurable_snd q1 f₁.2.2.2.1,
        by rw [e₁]; exact raySample_comp measurable_snd q1 (f₁.2.2.2.2.1 i₁), hB', o₁⟩
    have h1 := h275 Q k B _ _ _ _ j₀ j₁ φ φ _ _ _ _ f₀.1 hQ s₀ s₁ (fun _ => univ)
      (fun _ _ => ae_of_all _ fun _ => trivial)
    filter_upwards [h1] with e he h2 s t h3 h4 h5 h6
    have u₀ := flow_field f₀.1.1 j₀ B (U := V) (g₀ e.1)
    have u₁ := flow_field f₀.1.1 j₁ B (U := V') (g₁ e.2)
    have h7 : LocalRule k (fun _ => univ) (j₀.field B (.flow k 0 0) (U := V) (g₀ e.1))
        (Passage.fromRay V j₀.z (δ₀ e.1 i₀) (.flow k 0 0) φ 0)
        (Passage.fromRay V' j₁.z (δ₁ e.2 i₁) (.flow k 0 0) φ 0) s t :=
      he (u₀.trans (h2.trans u₁.symm)) 0 0 s t (by rw [e₀, e₁]; exact h3) (by rw [e₀]; exact h4)
        h5 h6
    rw [u₀, e₀, e₁] at h7
    exact h7

open Classical in
/-- The radius of the larger disc of a label. -/
def rad (L : Lab) : ℝ := if h : L.ok ⊤ then h.wider.choose else 1

/-- The larger disc of a label. -/
def wd (L : Lab) : Window := ballWin (ratC L.q) (rad L)

theorem rad_spec {L : Lab} (h : L.ok ⊤) :
    (L.ρ : ℝ) < rad L ∧ Metric.closedBall (ratC L.q) (rad L) ⊆ points (⊤ : Window) \ {0} := by
  have e : rad L = h.wider.choose := dite_eq_left h
  rw [e]; exact h.wider.choose_spec

theorem rad_pos {L : Lab} (h : L.ok ⊤) : 0 < rad L := h.1.trans (rad_spec h).1

theorem inside_wd {L : Lab} (h : L.ok ⊤) : insideCompactly L.win (wd L) := inside_disc (rad_spec h).1

theorem win_le {L : Lab} (h : L.ok ⊤) : L.win ≤ wd L := subset_closure.trans (inside_wd h).2

open Classical in
/-- The seeds in the larger disc. -/
def zs (L : Lab) (n : ℕ) : ℂ := if rs n ∈ points (wd L) then rs n else ratC L.q

theorem zs_mem {L : Lab} (h : L.ok ⊤) (n : ℕ) : zs L n ∈ points (wd L) := by
  unfold zs
  split_ifs with h1
  · exact h1
  · rw [wd, points_ball]; exact Metric.mem_ball_self (rad_pos h)

theorem zs_eq {L : Lab} {n : ℕ} (h : rs n ∈ points (wd L)) : zs L n = rs n := ite_eq_left h

variable {p : Seed} {S : ℝ → PlaneField → Ray}

/-- One label over a space which carries the conic field. -/
def Over (p : Seed) (S : ℝ → PlaneField → Ray) (φ : ℝ) {W : Type} [MeasurableSpace W] (J : Measure W)
    (X : W → PlaneField) (L : Lab) (Y : W → Std (wd L)) : Prop :=
  ∃ Λ : Measure (Std (wd L)),
    Cast J (plaw p) Λ X Y p.q (.plane p.r) p 0 id (S 0) L.win L.sh (wd L) (zs L) φ Prod.fst raysOf ∧
    ∀ i, Λ.map (fun e => (raysOf e i, moveField (around (wd L) (zs L i)) (zs L i) (φ * chi p.q) e.1)) =
        maximal (.flow p.q 0 0) (around (wd L) (zs L i)) (fun _ => φ * chi p.q)

theorem exists_chain (hp : p.good) (hk : p.q < 4) {Φ : WPField p.r → PlaneRay}
    (hS : ∀ α, Smp p Φ α (S α)) (φ : ℝ) (s : Finset Lab) :
    (∀ L ∈ s, L.ok ⊤) → ∃ (W : Type) (_ : MeasurableSpace W) (J : Measure W) (X : W → PlaneField)
      (Y : ∀ L : Lab, W → Std (wd L)), IsProbabilityMeasure J ∧ Measurable X ∧ J.map X = plaw p ∧
      (∀ q : W → Prop, (∀ᵐ e ∂J, q e) → ∀ᵐ H ∂plaw p, ∃ e, X e = H ∧ q e) ∧
      ∀ L ∈ s, Over p S φ J X L (Y L) := by
  classical
  have hprob := isProb_plaw hp
  induction s using Finset.induction_on with
  | empty =>
    intro _
    have : ∀ L : Lab, Nonempty (Std (wd L)) := fun L => inferInstance
    exact ⟨PlaneField, inferInstance, plaw p, id, fun L _ => Classical.arbitrary _, hprob, measurable_id,
      Measure.map_id, fun q hq => hq.mono fun H h => ⟨H, rfl, h⟩, fun L hL => absurd hL (Finset.notMem_empty L)⟩
  | insert L s hLs ih =>
    intro hok
    obtain ⟨W, mW, J, X, Y, h1, h2, h3, h4, h5⟩ := ih fun M hM => hok M (Finset.mem_insert_of_mem hM)
    have hL := hok L (Finset.mem_insert_self L s)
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
      Function.update (fun M e => Y M e.1) L Prod.snd, hJ', h2.comp measurable_fst, C.lX, fun q hq => ?_,
      fun M hM => ?_⟩
    · filter_upwards [h4 _ (hback q hq)] with H ⟨x, hx, y, hy⟩ using ⟨(x, y), hx, hy⟩
    · by_cases hML : M = L
      · subst hML
        rw [Function.update_self]
        exact ⟨Λ, C, hΛ⟩
      · rw [Function.update_of_ne hML]
        obtain ⟨Λ', C', hΛ'⟩ := h5 M ((Finset.mem_insert.1 hM).resolve_left hML)
        have C2 := Cast.comp (J' := J') C' measurable_fst hJ
        exact ⟨Λ', C2, hΛ'⟩

end IGBlueprint.Lib.N29_13Fin
