import IGBlueprint.Lib.N12_2FinBalUpl
import IGBlueprint.Lib.N8_2FinTop
import IGBlueprint.Lib.N9_4FinMirD

/-!
# Node 12.2: symmetric reference law, changing the top displacement

Node 8.2 with tests of both arcs of the double pass: `top_low2`, `top_lowerL` (after `N8_2FinTop`), and the mirror image:
`E2_mir`, `top_lower2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_2Fin.BalP

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin IGBlueprint.Lib.N8_2Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N7_3Fin (valid_iff)
open IGBlueprint.Lib.N8_4Fin (mir mir_mir)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {u : Wall} {g : Curve × Curve → ℝ≥0∞}

/-- **The truncated values.** -/
theorem top_low2 (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ (s : Side) (u : Wall), u.valid → Dbl k s u)
    (hu : u.valid) (ht : u.top < 0) (hg : Continuous g) (hU : UC2 g) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hgM : ∀ c, g c ≤ M) {b : ℕ → ℝ} (hbv : ∀ j, (u.changeTop (b j)).valid)
    (hb : Tendsto b atTop atTop) (n m : ℕ) :
    W2 k .left g n m u ≤ liminf (fun j => W2 k .left g (n + 1) (m + 1) (u.changeTop (b j))) atTop := by
  refine up_lowT hk h81 (HD .right) (w₀ := -u.top) (by linarith) hg hU hM hgM m n (fun j => u.changeTop (b j))
    (fun j => ini k .left (u.changeTop (b j))) (ini k .left u) (fun j => -b j)
    ⟨fun _ => rfl, fun _ => rfl, fun j => ?_, tendsto_neg_atTop_atBot.comp hb⟩ (fun j => inv_ini (hbv j))
    (inv_ini hu) ?_ (fun j => (up_value2 hk (HD .left _ (hbv j)) hg (n + 1) (m + 1)).2)
    (up_value2 hk (HD .left u hu) hg n m).2
  · show Rel k .left (passWord k .left (u.changeTop (b j))) (ext (passWord k .left u) (-b j) (2 * -u.top))
    rw [← ct_word hu (hbv j)]
    exact Rel.refl (N7_3Fin.passWord_ordered (hbv j)) fun r hr => (N8_4Fin.pw_cum .left (hbv j) hr).2.ge
  · show (passWord k .left u).total .left = _
    rw [pw_total hu]
    ring

theorem uc_lip2 {G : Curve × Curve → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x y, |G x - G y| ≤ K * dist x y) :
    UC2 fun x => ENNReal.ofReal (G x) := by
  intro ε hε
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hr1 : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨r / (K + 1), by positivity, fun a b hab => ?_⟩
  have h1 : G a ≤ G b + r := by
    have h2 := (le_abs_self _).trans (h a b)
    have h3 : K * dist a b ≤ r := by
      calc K * dist a b ≤ K * (r / (K + 1)) := mul_le_mul_of_nonneg_left hab hK
        _ ≤ (K + 1) * (r / (K + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = r := by field_simp
    linarith
  calc ENNReal.ofReal (G a) ≤ ENNReal.ofReal (G b + r) := ENNReal.ofReal_le_ofReal h1
    _ ≤ ENNReal.ofReal (G b) + ENNReal.ofReal r := ENNReal.ofReal_add_le
    _ ≤ _ := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact add_le_add le_rfl hr.le

/-- **The means of tests.** -/
theorem top_lowerL (hk : ordinary k) (h81 : StageJoin k) (HD : ∀ (s : Side) (u : Wall), u.valid → Dbl k s u)
    (hu : u.valid) (ht : u.top < 0) (hg : Continuous g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hgM : ∀ c, g c ≤ M) {b : ℕ → ℝ} (hbv : ∀ j, (u.changeTop (b j)).valid) (hb : Tendsto b atTop atTop)
    {c : ℝ≥0∞} (hc : c < E2 k .left g u) : ∀ᶠ j in atTop, c < E2 k .left g (u.changeTop (b j)) := by
  obtain ⟨G, h0, h1, h2, h3, h4, h5⟩ := exists_lip hg.lowerSemicontinuous hM hgM
  have hGc : ∀ K, Continuous (G K) := fun K => (LipschitzWith.of_dist_le_mul (K := (K : ℝ≥0)) fun x y => by
    rw [Real.dist_eq]
    exact_mod_cast h2 K x y).continuous
  have hGc' : ∀ K, Continuous fun x => ENNReal.ofReal (G K x) := fun K =>
    ENNReal.continuous_ofReal.comp (hGc K)
  have hD := HD .left u hu
  obtain ⟨K, hK⟩ : ∃ K : ℕ, c < E2 k .left (fun x => ENNReal.ofReal (G K x)) u := by
    have e : E2 k .left g u = ⨆ K : ℕ, E2 k .left (fun x => ENNReal.ofReal (G K x)) u := by
      unfold E2
      refine (lintegral_congr fun h => (h5 (bothPasses k .left u h)).symm).trans
        (lintegral_iSup' (f := fun K h => ENNReal.ofReal (G K (bothPasses k .left u h)))
          (fun K => (hGc' K).measurable.comp_aemeasurable hD.meas)
          (.of_forall fun x K K' hKK => ENNReal.ofReal_le_ofReal (h3 _ hKK)))
    rw [e] at hc
    exact lt_iSup_iff.1 hc
  have hKM : ∀ x, ENNReal.ofReal (G K x) ≤ M := fun x => (h4 K x).trans (hgM x)
  obtain ⟨n, m, h6⟩ := reach2 hk hD (hGc' K) hK
  have h7 := h6.trans_le (top_low2 hk h81 HD hu ht (hGc' K) (uc_lip2 (Nat.cast_nonneg K) (h2 K)) hM hKM hbv hb n m)
  filter_upwards [eventually_lt_of_lt_liminf h7] with j hj
  refine hj.trans_le ((low2 hk (HD .left _ (hbv j)) (hGc' K) _ _).trans ?_)
  exact lintegral_mono fun x => h4 K _

/-! ### The mirror image -/

/-- Mirrored pairs. -/
def mir2 (z : Curve × Curve) : Curve × Curve := (mir z.1, mir z.2)

theorem mir2_mir2 (z : Curve × Curve) : mir2 (mir2 z) = z := Prod.ext (mir_mir _) (mir_mir _)

theorem mir2_cont : Continuous mir2 := (mir_cont.comp continuous_fst).prodMk (mir_cont.comp continuous_snd)

theorem dnPay2_mir (g : Curve × Curve → ℝ≥0∞) {A D : Curve} (h : N7_3Fin.Walk s A ∧ A.Simple ∧ A.finish = pole)
    (hD : D.trace ⊆ closure half) :
    dnPay2 (fun c => g (mir2 c)) s.opp (mir A) (mir D) = dnPay2 g s A D := by
  rw [← dnPay_gOf g s A, ← dnPay_mir (gOf g A) h hD, ← dnPay_gOf]
  congr 1
  funext c
  show g (mir (mir A), mir c.rev) = g (A, (mir c).rev)
  rw [mir_mir, mir_rev]

theorem W2_mir (hk : ordinary k) (hD : Dbl k s u) (hg : Continuous g) (n m : ℕ) :
    W2 k s.opp (fun c => g (mir2 c)) n m u = W2 k s g n m u := by
  unfold W2
  rw [ini_mir]
  refine val_mir hk (fun x c hx hE hG => ?_) n (inv_ini hD.valid) (up_value2 hk hD hg n m).2
  have hA := arc_facts hk hx hE
  have hv := rem_valid hk hx hE hG.1
  unfold Ψ2
  rw [remOf_mir (arc_spec hA).1, ini_mir]
  exact val_mir hk (fun y d hy hEd _ => dnPay2_mir g hA (arc_sub hy (ends_walk hEd))) m
    (inv_ini (flip_valid hv)) hG.2

theorem E2_mir (HD : ∀ (s : Side) (u : Wall), u.valid → Dbl k s u) (hk : ordinary k) (hu : u.valid) (s : Side)
    (hg : Continuous g) : E2 k s.opp (fun c => g (mir2 c)) u = E2 k s g u := by
  have key : ∀ (s : Side) {g : Curve × Curve → ℝ≥0∞}, Continuous g →
      E2 k s g u ≤ E2 k s.opp (fun c => g (mir2 c)) u := fun s g hg => by
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨n, m, h⟩ := reach2 hk (HD s u hu) hg hc
    rw [← W2_mir hk (HD s u hu) hg n m] at h
    exact h.trans_le (low2 hk (HD s.opp u hu) (hg.comp mir2_cont) n m)
  refine le_antisymm ?_ (key s hg)
  have h := key s.opp (hg.comp mir2_cont)
  rw [N9_4Fin.opp2] at h
  refine h.trans_eq ?_
  congr 1
  funext c
  exact congrArg g (mir2_mir2 c)

/-- **The means along walls with changed top displacement**, on both sides. -/
theorem top_lower2 (hk : ordinary k) (HD : ∀ (s : Side) (u : Wall), u.valid → Dbl k s u) (s : Side)
    (hu : u.valid) (ht : u.top < 0) (hg : Continuous g) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hgM : ∀ c, g c ≤ M) {b : ℕ → ℝ} (hbv : ∀ j, (u.changeTop (b j)).valid) (hb : Tendsto b atTop atTop)
    {c : ℝ≥0∞} (hc : c < E2 k s g u) : ∀ᶠ j in atTop, c < E2 k s g (u.changeTop (b j)) := by
  have h81 : StageJoin k := fun w v hM hA => clause_one hk hM hA
  cases s
  · exact top_lowerL hk h81 HD hu ht hg hM hgM hbv hb hc
  · have e : ∀ v : Wall, v.valid → E2 k .left (fun c => g (mir2 c)) v = E2 k .right g v := fun v hv =>
      E2_mir HD hk hv .right hg
    rw [← e u hu] at hc
    filter_upwards [top_lowerL hk h81 HD hu ht (hg.comp mir2_cont) hM (fun c => hgM _) hbv hb hc] with j hj
    rwa [← e _ (hbv j)]

end IGBlueprint.Lib.N12_2Fin.BalP
