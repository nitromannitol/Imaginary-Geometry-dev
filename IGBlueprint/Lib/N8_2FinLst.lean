import IGBlueprint.Lib.N8_2FinEnd
import IGBlueprint.Lib.N8_2FinPay
import IGBlueprint.Lib.N8_2FinCpl

/-!
# Node 8.2: the end of the first pass, in the mean

`far_det`: the payoff of the first pass that ends along the boundary against those of passes that end
with a last piece from a remote mark. `far_end`: the same for the values from the states before the
connector to the remote mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts heights_cum not_spot spots lam_pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k w₀ : ℝ}

theorem far_det (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ u : Wall, u.valid → Dbl k .right u)
    (hw : 0 < w₀) {g : Curve → ℝ≥0∞} (hg : Continuous g) (hU : UC g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ c, g c ≤ M) (m : ℕ) {u : Wall} {x : St} (hI : Inv k .left u x) (hr : ¬ x.2.1.ready)
    (hE : sit .left x.2.1 = ∅) (ht : x.2.1.total .left = -2 - w₀)
    (hA : ∃ h, (upPass k .left u h).arc = arcOf x (alongRay .left)) {us : ℕ → Wall} {X : ℕ → St}
    (hX : ∀ j, Inv k .left (us j) (X j)) {Y : ℕ → ℝ} (hY : ∀ j, Y j < 0) (hYt : Tendsto Y atTop atBot) {c : ℝ}
    (ho : ∀ j, (ext x.2.1 (Y j) c).ordered) (hXw : ∀ j, (X j).2.1 = (ext x.2.1 (Y j) c).atNewRoot k (Y j))
    (hXc : ∀ j, EqOn (ch (X j)) (ch x ∘ translate (Y j : ℂ)) (closure half)) {a : ℕ → Stage}
    (ha : ∀ j, Fit .left (X j).2.1 (a j)) (hl : ∀ j, (a j).life = ⊤)
    (hAj : ∀ j, ∃ h, (upPass k .left (us j) h).arc = arcOf (X j) (a j).path) {R : ℕ → ℝ}
    (hR0 : ∀ j, 0 < R j) (hR : Tendsto R atTop atTop)
    (hRa : ∀ j, ∀ z ∈ (a j).path.finiteTrace, R j ≤ ‖z + (Y j : ℂ)‖) :
    Ψ k .left g m u (arcOf x (alongRay .left)) ≤
      liminf (fun j => Ψ k .left g (m + 1) (us j) (arcOf (X j) (a j).path)) atTop := by
  obtain ⟨g1, g2, g3, l, d, y, ys, e, h1, h2, h3, h4, h5, h6, h7⟩ := end_conv hk hI hr hE hw ht hA hX hY hYt ho
    hXw hXc ha hl hAj hR0 hR hRa
  obtain ⟨N, hN⟩ := eventually_atTop.1 h7
  have hNt : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  rw [← liminf_nat_add _ N]
  have h8 := pay_axis hk h81 HD hw hg hU hM hb m g1 (fun j => g2 (j + N)) (g3.sub hNt) h1 (h4.comp hNt) h2 h3
    (h5.comp hNt) fun j => (hN (j + N) (Nat.le_add_left _ _)).2
  unfold Ψ
  rw [h6]
  refine h8.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun j => ?_)))
  rw [(hN (j + N) (Nat.le_add_left _ _)).1]
  rfl

/-- The left partial sums seen from the remote mark. -/
theorem far_cum (hk : ordinary k) {w : Word} {Y c : ℝ} (hY : Y < 0) (ho : (ext w Y c).ordered)
    (hE : ∀ r, 0 ≤ r → w.cum .left r = w.total .left) {r : ℝ} (hr : 0 ≤ r) :
    ((ext w Y c).atNewRoot k Y).cum .left r = w.total .left + c := by
  set v := (ext w Y c).atNewRoot k Y with hv
  have ov : v.ordered := N5_2.word_ordered _ _ _ _
  obtain ⟨S₁, f1, g1⟩ := N8_4Fin.heights_root hk.1 (ext w Y c) Y
  have hf : ∀ {T : Set ℝ}, T.Finite → ∀ b : ℝ, ∀ᶠ z in 𝓝[>] r, -z + b ∉ T := fun {T} hT b => by
    have h5 : ((fun r : ℝ => -r + b) ⁻¹' T).Finite :=
      hT.preimage fun a _ b' _ e => by simpa using e
    filter_upwards [(N8_4Fin.off_finite h5 r).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h6 h7
      using h6 (ne_of_gt h7)
  obtain ⟨z, h1, h2, h3, h4, h6⟩ := ((N7_3Fin.cum_right_cont ov .left r).and ((hf f1 0).and
    ((hf (Finset.finite_toSet (spots v .left)) 0).and ((hf (Finset.finite_toSet (spots (ext w Y c) .left)) Y).and
      self_mem_nhdsWithin)))).exists
  have h7 : 0 < z := hr.trans_lt h6
  rw [add_zero] at h2 h3
  have h8 := g1 _ h2
  rw [heights_cum ov .left (by simp only [Side.sign]; linarith) (not_spot h3),
    heights_cum ho .left (by simp only [Side.sign]; linarith) (not_spot h4), (ext_cum w Y c _).1] at h8
  have h9 := mul_left_cancel₀ (mul_ne_zero (N7_3Fin.sign_ne .left) (lam_pos hk.1).ne') h8
  simp only [Side.sign, neg_mul, one_mul, neg_neg, neg_add] at h9
  rw [hE _ (by linarith), ite_eq_left (by rw [abs_of_neg hY]; linarith)] at h9
  rw [← h1]
  linarith

theorem cum_const {w : Word} (hw : w.ordered) (hE : sit .left w = ∅) {r : ℝ} (hr : 0 ≤ r) :
    w.cum .left r = w.total .left := by
  rw [N14_1.cum_list', N8_3Fin.total_eq_sum]
  congr 1
  refine List.map_congr_left fun m hm => ite_eq_left ?_
  have h1 := N14_1.left_nonpos hw (m := m) hm
  rcases h1.eq_or_lt with h2 | h2
  · rw [h2, abs_zero]; exact hr
  · have : m.1 ∈ sit .left w := ⟨⟨m.2, hm⟩, by show 0 < Side.left.sign * m.1; simp only [Side.sign]; linarith⟩
    rw [hE] at this
    exact this.elim

theorem sit_ext {w : Word} {Y c : ℝ} (hY : Y < 0) : sit .left (ext w Y c) = insert Y (sit .left w) := by
  ext x
  unfold sit
  simp only [mem_inter_iff, mem_insert_iff, ext_sites]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inl h1
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨.inr rfl, by show 0 < Side.left.sign * x; simp only [Side.sign]; linarith⟩
    · exact ⟨.inl h1, h2⟩

/-- The nearest site. -/
theorem nxt_eq {w : Word} {p : ℝ} (hp : p ∈ sit .left w) (h : ∀ q ∈ sit .left w, |p| ≤ |q|) :
    nxt .left w = p := by
  have h1 : 0 < Side.left.sign * p := hp.2
  unfold nxt
  have h2 : IsLeast (abs '' sit .left w) |p| := ⟨⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact h q hq⟩
  rw [h2.csInf_eq]
  simp only [Side.sign] at h1 ⊢
  rw [abs_of_neg (by linarith)]
  ring

end IGBlueprint.Lib.N8_2Fin
