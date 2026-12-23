import IGBlueprint.Lib.N37_4FinPsH
import IGBlueprint.Lib.N37_4FinRay
import IGBlueprint.Lib.N37_4FinLawTwin
import IGBlueprint.Lib.N29_8GeoSamp
import IGBlueprint.Lib.N29_2Closed

/-!
# Node 37.4: the second ray runs through the faces, almost surely

`ae_apart`: almost surely the twins in all windows are pairs of rays of the plane in their order. `two_of`: this gives `Two`.
`passStep`: the step `PassStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Prop
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_6Fin
open IGBlueprint.Lib.N29_8Geo (Pair)

variable {U V : Window} {p : Seed} {h : Fld U} {x y : Ray} {e e₂ : PlaneRay} {B : Ray} {g : PlaneField} {M : ℤ} {T t₁ θ φ : ℝ}

/-- The second ray of the plane pair is in order with the first one. -/
def Apart (p : Seed) (θ φ : ℝ) (a b : Ray) : Prop :=
  ∃ e₂ : PlaneRay, Fine e₂ ∧ b = e₂.sequence ∧ ∀ e₁ : PlaneRay, Fine e₁ → a = e₁.sequence → Pair p θ φ e₁ e₂

/-- **Almost every pair of rays of the plane is in order.** -/
theorem ae_apart {θ : Fin 2 → ℝ} (hp : p.good) (hk : p.q < 4) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) {Ω' : Type} [MeasurableSpace Ω']
    (P' : Measure Ω') (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray) (hg : conicPair p P' θ h' γ') :
    ∀ᵐ x ∂P', Apart p (θ 0) (θ 1) (γ' x 0).ground ((γ' x 0).companion (γ' x 1)) := by
  have h6 := N29_8Geo.ae_pair (@N29_2Closed.n29_1_of @N27_5Closed.n27_5 N28_2Proof.n28_2)
    (@N29_2Closed.n29_2_of @N27_5Closed.n27_5 N28_2Proof.n28_2) hp hk hg hd
  obtain ⟨e', -, h7⟩ := N29_7Fin.sample_ray hp hk hg 1
  filter_upwards [h6, h7] with x h1 ⟨_, h2, i, _, h3⟩
  have h4 : (γ' x 0).companion (γ' x 1) = (((e' x).addIndex i).addIndex (γ' x 0).groundIndex).sequence := by
    show (γ' x 1).addIndex _ = _
    rw [h3]; exact PlaneTurn.sequence_addIndex _ _
  exact ⟨_, (h2.addIndex i).addIndex _, h4, fun e₁ hf he => h1 e₁ _ hf ((h2.addIndex i).addIndex _) he h4⟩

theorem gap_of {f g k : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hk : ProperLine k) (lo : Below f k) (hi : Below k g) {s : ℝ}
    (h1 : k s ∉ range f) (h2 : k s ∉ range g) : k s ∈ Gap f g := by
  constructor
  · have h5 : k s ∈ upSet f ∪ downSet f := by rw [hf.sides'.2.2.2.1]; exact h1
    exact h5.resolve_right (lo.up hk s)
  · have h5 : k s ∈ upSet g ∪ downSet g := by rw [hg.sides'.2.2.2.1]; exact h2
    exact h5.resolve_left (hi.down hk s)

theorem gap_ranges {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {z : ℂ} (h : z ∈ Gap f g) : z ∉ range f ∧ z ∉ range g := by
  have a1 : z ∈ upSet f ∪ downSet f := Or.inl h.1
  have a2 : z ∈ upSet g ∪ downSet g := Or.inr h.2
  rw [hf.sides'.2.2.2.1] at a1
  rw [hg.sides'.2.2.2.1] at a2
  exact ⟨a1, a2⟩

theorem deck_swap (M : ℤ) (f : ℝ → ℂ) : deck 1 ∘ (deck M ∘ f) = deck M ∘ (deck 1 ∘ f) := by
  funext t; simp only [Function.comp_apply, deck]; push_cast; ring

theorem deck_range (M : ℤ) {f : ℝ → ℂ} {z : ℂ} (h : deck M z ∈ range (deck M ∘ f)) : z ∈ range f := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, add_right_cancel ht⟩

/-- **The twin gives the two lines.** -/
theorem duo_of (w : Twin p θ φ h x y V e B g M) (ha : Apart p θ φ e.sequence B) (hT : T ∈ Alive U x) (ht : t₁ ∈ Alive U y)
    (hV : ∀ u ≤ T, cexp (Ray.logPath U x u) ∈ points V) (hV' : ∀ u ≤ t₁, cexp (Ray.logPath U y u) ∈ points V) :
    ∃ e k, Duo U x y T t₁ e k := by
  obtain ⟨e₂, hf₂, hB, hP⟩ := ha
  have hP := hP e w.fine rfl
  have hf := w.fine.line
  have hg : ProperLine (deck 1 ∘ e.tipLog) := Ln.line' ⟨w.fine, w.below⟩
  have m := mate_of_twin w hT hV
  have hkM : ProperLine (deck M ∘ e₂.tipLog) := by
    rw [← tipLog_turn]; exact (hf₂.addIndex M).line
  have hlo : Below (e.addIndex M).tipLog (deck M ∘ e₂.tipLog) := by
    rw [tipLog_turn]; exact N29_9Fin.below_shift hf hf₂.line hP.below.1 M
  have hhi : Below (deck M ∘ e₂.tipLog) (deck 1 ∘ (e.addIndex M).tipLog) := by
    rw [tipLog_turn, deck_swap]; exact N29_9Fin.below_shift hf₂.line hg hP.below.2 M
  refine ⟨e.addIndex M, deck M ∘ e₂.tipLog, m, hkM, hlo, hhi, fun s t hst => ?_, ht, fun t htt => ?_⟩
  · obtain ⟨r, hr, h1⟩ := N29_9Fin.dense_gap hP hst
    obtain ⟨h2, h3⟩ := gap_ranges hf hg h1
    refine ⟨r, hr, gap_of m.ln.fine.line m.ln.line' hkM hlo hhi (fun h => h2 ?_) fun h => h3 ?_⟩
    · rw [tipLog_turn] at h; exact deck_range M h
    · rw [tipLog_turn, deck_swap] at h; exact deck_range M h
  · have h0 : around U 0 = U := N25_6Fin.around_zero U
    have hc := w.snd t₁ (by rw [h0]; exact ht) (by
      intro u hu; rw [h0]
      show cexp (deck 0 (Ray.logPath U y u)) ∈ _
      rw [N29_5Fin.exp_deck]; exact hV' u hu)
    rw [h0, hB] at hc
    have h1 := hc.pos t htt
    rw [(sheet_line hf₂ p φ 0).2.1] at h1
    have h2 : deck 0 (e₂.tipLog t) = deck 0 (Ray.logPath U y t) - tn M := h1
    have h3 : Ray.logPath U y t = e₂.tipLog t + tn M := by
      simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero] at h2
      rw [h2]; ring
    rw [h3, Function.comp_apply]; unfold deck tn; ring

/-- **The two rays of the sample.** -/
theorem two_of (r : Rays U x) (hx : N25_1Fin.Rg p U x) (hy : N25_1Fin.Rg p U y) (hw : N28_2Fin.Fine U y) (he : Ray.escapes U 0 y)
    (ht : ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) U → ∃ e B g M, Twin p θ φ h x y (cw a) e B g M ∧ Apart p θ φ e.sequence B) :
    Two U x y where
  r := r
  fine := hw
  esc := esc_of he
  duo := fun T hT t₁ ht₁ => by
    obtain ⟨K, hKU, hK, h1⟩ := past_compact (θ := 0) hx r.fine T hT
    obtain ⟨K', hKU', hK', h1'⟩ := past_compact (θ := 0) hy hw t₁ ht₁
    obtain ⟨a, b, hab, hb, hKa⟩ := exists_window hx.ex (hK.union hK') (union_subset hKU hKU')
    obtain ⟨e, B, g, M, w, hA⟩ := ht a b hab hb
    refine duo_of w hA hT ht₁ (fun u hu => hKa (Or.inl ?_)) fun u hu => hKa (Or.inr ?_)
    · have h2 := h1 u hu
      have h3 : (Passage.logLine U x p 0 0).pos u = deck 0 (Ray.logPath U x u) := rfl
      rwa [h3, N29_5Fin.exp_deck] at h2
    · have h2 := h1' u hu
      have h3 : (Passage.logLine U y p 0 0).pos u = deck 0 (Ray.logPath U y u) := rfl
      rwa [h3, N29_5Fin.exp_deck] at h2

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Almost surely the pair of rays has the properties `Two`.** -/
theorem ae_two (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) :
    ∀ᵐ x ∂P, Two U (d.first x) (d.second x) ∧ Ray.escapes U 0 (d.second x) := by
  have h1 := ae_pairs d m P hd
  have h2 := ae_rays d m P hd
  obtain ⟨hp, hk, hU, h0, h01, h3, hg⟩ := hd
  have hdf : d.θ 1 - d.θ 0 ∈ Ioo 0 (p.r / p.σ) := ⟨by linarith, by linarith⟩
  have h4 : ∀ᵐ x ∂P, ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) U →
      ∃ e B g M, Twin p (d.θ 0) (d.θ 1) (d.h x) (d.γ x 0) (d.γ x 1) (cw a) e B g M ∧ Apart p (d.θ 0) (d.θ 1) e.sequence B := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hc : Pr (cw a) (cw b) ∧ insideCompactly (cw b) U
    · exact (ae_twin_with hp hk.2 hU hg hdf hc.1 hc.2 (Q := fun a b _ => Apart p (d.θ 0) (d.θ 1) a b)
        fun P' h' γ' hg' => ae_apart hp hk.2 hdf P' h' γ' hg').mono fun _ hx _ _ => hx
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [h1, h2, h4] with x a1 a2 a3
  exact ⟨two_of a2 (a1.1 0).1 (a1.1 1).1 (a1.1 1).2.1 (a1.1 1).2.2 a3, (a1.1 1).2.2⟩

/-- **`PassStep`.** -/
theorem passStep : PassStep := by
  intro p U Ω _ d m P hd
  exact (ae_two d m P hd).mono fun x H D₀ hD => H.1.passes hD H.2

end IGBlueprint.Lib.N37_4Fin
