import IGBlueprint.Lib.N8_4FinLow
import IGBlueprint.Lib.N8_4FinFar

/-!
# Node 8.4: lower semicontinuity of the values along related states

`val_low`: let `R X x` relate sequences of states to a limit state, be kept by connectors and by active
pieces that follow a coupling `Cp`, and let the payoffs be lower semicontinuous at the last pieces. Then
the values with `e` additional pieces are lower semicontinuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit Facts)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side}

/-- The step at a ready state. -/
def Act (k : ℝ) (s : Side) (Φs : ℕ → Curve → ℝ≥0∞) (Φ : Curve → ℝ≥0∞) (Gs : ℕ → Curve → Prop)
    (G : Curve → Prop) (e : ℕ) (R : (ℕ → St) → St → Prop) (ns : ℕ → ℕ) (X : ℕ → St) (x : St) : Prop :=
  ∃ (N : ℕ) (T : ℕ → ℝ ≃o ℝ) (E : ℕ → Curve → Curve → Prop),
    Cp k x.2.1 T (fun j => chordal k (X (j + N)).2.1) E ∧
    (∀ a, Fit s x.2.1 a → a.life ≠ ⊤ → ∀ ms : ℕ → ℕ, Tendsto ms atTop atTop → ∀ (d : ℕ → ℝ≥0)
      (b : ℕ → Stage), (∀ i, 0 < d i) → Tendsto (fun i => (d i : ℝ)) atTop (𝓝 1) →
      (∀ i, Fit s (X (ms i + N)).2.1 (b i)) → (∀ i, Scaled (d i) a (b i)) →
      (∀ i, (b i).path = a.path.map (dilation (d i))) →
      (∀ z ∈ x.2.1.breaks, a.path.finish = realPt z → ∀ᶠ i in atTop, T (ms i) z = d i * z) →
      R (fun i => actS (X (ms i + N)) (b i)) (actS x a)) ∧
    (∀ a, Fit s x.2.1 a → a.life = ⊤ → ∀ ms : ℕ → ℕ, Tendsto ms atTop atTop → ∀ b : ℕ → Stage,
      (∀ i, Fit s (X (ms i + N)).2.1 (b i)) → Tendsto (fun i => (b i).path) atTop (𝓝 a.path) →
      (∀ᶠ i in atTop, E (ms i) a.path (b i).path) → G (arcOf x a.path) →
      (∀ i, (b i).life = ⊤ → Gs (ns (ms i + N)) (arcOf (X (ms i + N)) (b i).path)) →
      ∀ m, Φ (arcOf x a.path) ≤ liminf (fun i => outS (Φs (ns (ms i + N)))
        (val k s (Φs (ns (ms i + N))) (e + m)) (X (ms i + N)) (b i)) atTop)

theorem fit_finish {w : Word} {a : Stage} (ha : Fit s w a) (hl : a.life ≠ ⊤) : a.path.finish ≠ pole := by
  obtain ⟨xa, Sa, -, -⟩ := ha.stop_at (lt_top_iff_ne_top.2 hl)
  rw [Sa.fin]
  exact OnePoint.coe_ne_infty _

/-- **Lower semicontinuity of the values.** -/
theorem val_low (hk : ordinary k) (hF : AeFit k s) {us : ℕ → Wall} {u : Wall}
    {Φs : ℕ → Curve → ℝ≥0∞} {Φ : Curve → ℝ≥0∞} {Gs : ℕ → Curve → Prop} {G : Curve → Prop} {e : ℕ}
    {R : (ℕ → St) → St → Prop}
    (hrd : ∀ X x, R X x → ∀ᶠ j in atTop, ((X j).2.1.ready ↔ x.2.1.ready))
    (hsub : ∀ X x (ms : ℕ → ℕ), Tendsto ms atTop atTop → R X x → R (fun j => X (ms j)) x)
    (hcon : ∀ (ns : ℕ → ℕ) X x, R X x → (∀ j, Inv k s (us (ns j)) (X j)) → Inv k s u x →
      ¬ x.2.1.ready → sit s x.2.1 ≠ ∅ →
      (∀ᶠ j in atTop, sit s (X j).2.1 ≠ ∅) ∧ R (fun j => conS k s (X j)) (conS k s x))
    (hact : ∀ (ns : ℕ → ℕ) X x, Tendsto ns atTop atTop → R X x → (∀ j, Inv k s (us (ns j)) (X j)) →
      Inv k s u x → x.2.1.ready → Act k s Φs Φ Gs G e R ns X x)
    (hend : ∀ (ns : ℕ → ℕ) X x, Tendsto ns atTop atTop → R X x → (∀ j, Inv k s (us (ns j)) (X j)) →
      Inv k s u x → ¬ x.2.1.ready → (∀ j, ¬ (X j).2.1.ready) → sit s x.2.1 = ∅ →
      G (arcOf x (alongRay s)) →
      (∀ j, sit s (X j).2.1 = ∅ → Gs (ns j) (arcOf (X j) (alongRay s))) →
      ∀ m, Φ (arcOf x (alongRay s)) ≤ liminf (fun j => val k s (Φs (ns j)) (e + m + 1) (X j)) atTop)
    (n : ℕ) : ∀ (ns : ℕ → ℕ) (X : ℕ → St) (x : St), Tendsto ns atTop atTop → R X x →
      (∀ j, Inv k s (us (ns j)) (X j)) → Inv k s u x →
      (∀ j, gd k s (Φs (ns j)) (Gs (ns j)) (fun _ => True) (e + n) (X j)) →
      gd k s Φ G (fun _ => True) n x →
      val k s Φ n x ≤ liminf (fun j => val k s (Φs (ns j)) (e + n) (X j)) atTop := by
  induction n with
  | zero => intros; exact zero_le
  | succ n ih =>
    intro ns X x hns hR hX hx hgX hgx
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hrd X x hR)
    have hN₀t : Tendsto (fun j => j + N₀) atTop atTop := tendsto_add_atTop_nat N₀
    rw [← liminf_nat_add _ N₀]
    -- all states are ready or not at the same time
    suffices key : ∀ (ns : ℕ → ℕ) (X : ℕ → St), Tendsto ns atTop atTop → R X x →
        (∀ j, Inv k s (us (ns j)) (X j)) →
        (∀ j, gd k s (Φs (ns j)) (Gs (ns j)) (fun _ => True) (e + (n + 1)) (X j)) →
        (∀ j, (X j).2.1.ready ↔ x.2.1.ready) →
        val k s Φ (n + 1) x ≤ liminf (fun j => val k s (Φs (ns j)) (e + (n + 1)) (X j)) atTop from
      key (fun j => ns (j + N₀)) (fun j => X (j + N₀)) (hns.comp hN₀t) (hsub X x _ hN₀t hR)
        (fun j => hX _) (fun j => hgX _) fun j => hN₀ _ (Nat.le_add_left _ _)
    clear hR hX hgX hns hN₀ hN₀t N₀ ns X
    intro ns X hns hR hX hgX hr0
    by_cases hr : x.2.1.ready
    · -- an active piece
      obtain ⟨N, T, E, ⟨J, B, g, hJ, hB, hg, hae⟩, h1, h2⟩ := hact ns X x hns hR hX hx hr
      have hNt : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
      rw [← liminf_nat_add _ N]
      have hrj : ∀ j, (X j).2.1.ready := fun j => (hr0 j).2 hr
      have : IsProbabilityMeasure (chordal k x.2.1) :=
        StageLaw.isProbabilityMeasure_chordal hk.1 hr.1
      have e1 : ∀ j, val k s (Φs (ns j)) (e + (n + 1)) (X j) =
          ∫⁻ c, outS (Φs (ns j)) (val k s (Φs (ns j)) (e + n)) (X j) (rdr k (X j).2.1 c)
            ∂chordal k (X j).2.1 := fun j => by
        show val k s _ (e + n + 1) _ = _
        rw [val, ite_eq_left (hrj j)]
      have e2 : val k s Φ (n + 1) x =
          ∫⁻ c, outS Φ (val k s Φ n) x (rdr k x.2.1 c) ∂chordal k x.2.1 := by
        rw [val, ite_eq_left hr]
      simp only [e1, e2]
      have hgj := fun j => (hgX j).2.1 (hrj j)
      have hgx' := hgx.2.1 hr
      have hfj := fun j => ae_fit hF hk (hX j) (hrj j)
      refine coupled_low (μ := chordal k x.2.1) (ν := fun j => chordal k (X (j + N)).2.1) (J := J) hJ hB
        (fun j => (hgj (j + N)).1) (fun j => (hg j).and ((hfj (j + N)).and (hgj (j + N)).2)) ?_
      filter_upwards [ae_fit hF hk hx hr, hgx'.2, hae] with c hc hc2 hc3 ms hms c' hgs hBs
      obtain ⟨hcp, hcF, hcf⟩ := hc
      obtain ⟨h3, h4⟩ := hc3 ms hms c' (fun i => (hgs i).1) hBs
      by_cases hl : (rdr k x.2.1 c).life = ⊤
      · have hfin : c.finish = pole := by
          rw [← hcp]
          exact StrongMarkov.path_finish' hcf.gen hl
        obtain ⟨h5, h6⟩ := h4 hfin
        have e4 : outS Φ (val k s Φ n) x (rdr k x.2.1 c) = Φ (arcOf x (rdr k x.2.1 c).path) := by
          unfold outS
          rw [ite_eq_left hl]
        rw [e4]
        refine h2 _ hcf hl ms hms (fun i => rdr k (X (ms i + N)).2.1 (c' i))
          (fun i => (hgs i).2.1.2.2) ?_ ?_ (hc2.1 hl) (fun i => (hgs i).2.2.1) n
        · rw [hcp]
          exact h5.congr fun i => (hgs i).2.1.1.symm
        · filter_upwards [h6] with i hi
          rw [hcp, (hgs i).2.1.1]
          exact hi
      · have hfin : c.finish ≠ pole := by
          rw [← hcp]
          exact fit_finish hcf hl
        obtain ⟨d, hd0, hd, h5, h6⟩ := h3 hfin
        obtain ⟨M, hM⟩ := eventually_atTop.1 h5
        have hMt : Tendsto (fun i => i + M) atTop atTop := tendsto_add_atTop_nat M
        rw [← liminf_nat_add _ M]
        set b : ℕ → Stage := fun i => rdr k (X (ms (i + M) + N)).2.1 (c' (i + M)) with hb
        have hbp : ∀ i, (b i).path = (rdr k x.2.1 c).path.map (dilation (d (i + M))) := fun i => by
          rw [show (b i).path = c' (i + M) from (hgs (i + M)).2.1.1, hcp]
          exact hM _ (Nat.le_add_left _ _)
        have hbf : ∀ i, Fit s (X (ms (i + M) + N)).2.1 (b i) := fun i => (hgs (i + M)).2.1.2.2
        have hbs : ∀ i, Scaled (d (i + M)) (rdr k x.2.1 c) (b i) := fun i =>
          scaled_of_path hcF (hgs (i + M)).2.1.2.1 (hd0 _) (hbp i)
        have hbl : ∀ i, (b i).life ≠ ⊤ := fun i => by
          rw [(hbs i).life]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hl
        have h7 := h1 _ hcf hl (fun i => ms (i + M)) (hms.comp hMt) (fun i => d (i + M)) b
          (fun i => hd0 _) (hd.comp hMt) hbf hbs hbp fun z hz he =>
            hMt.eventually (h6 z hz (by rw [← hcp]; exact he))
        have h8 := ih (fun i => ns (ms (i + M) + N)) _ _ (hns.comp (hNt.comp (hms.comp hMt))) h7
          (fun i => inv_act (hX _) (hbf i) (hbl i)) (inv_act hx hcf hl)
          (fun i => (hgs (i + M)).2.2.2 (hbl i)) (hc2.2 hl)
        have e4 : outS Φ (val k s Φ n) x (rdr k x.2.1 c) = val k s Φ n (actS x (rdr k x.2.1 c)) := by
          unfold outS
          rw [ite_eq_right hl]
        rw [e4]
        refine h8.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun i => ?_)))
        show _ = outS _ _ _ (b i)
        unfold outS
        rw [ite_eq_right (hbl i)]
    · have hrj : ∀ j, ¬ (X j).2.1.ready := fun j => (hr0 j).not.2 hr
      by_cases hE : sit s x.2.1 = ∅
      · have e2 : val k s Φ (n + 1) x = Φ (arcOf x (alongRay s)) := by
          rw [val, ite_eq_right hr, ite_eq_left hE]
        rw [e2]
        exact hend ns X x hns hR hX hx hr hrj hE ((hgx.2.2 hr).1 hE)
          (fun j hj => ((hgX j).2.2 (hrj j)).1 hj) n
      · obtain ⟨h1, h2⟩ := hcon ns X x hR hX hx hr hE
        obtain ⟨M, hM⟩ := eventually_atTop.1 h1
        have hMt : Tendsto (fun i => i + M) atTop atTop := tendsto_add_atTop_nat M
        rw [← liminf_nat_add _ M]
        have hEj : ∀ j, sit s (X (j + M)).2.1 ≠ ∅ := fun j => hM _ (Nat.le_add_left _ _)
        have e2 : val k s Φ (n + 1) x = val k s Φ n (conS k s x) := by
          rw [val, ite_eq_right hr, ite_eq_right hE]
        have e1 : ∀ j, val k s (Φs (ns (j + M))) (e + (n + 1)) (X (j + M)) =
            val k s (Φs (ns (j + M))) (e + n) (conS k s (X (j + M))) := fun j => by
          show val k s _ (e + n + 1) _ = _
          rw [val, ite_eq_right (hrj _), ite_eq_right (hEj j)]
        simp only [e1, e2]
        exact ih (fun j => ns (j + M)) _ _ (hns.comp hMt) (hsub _ _ _ hMt h2)
          (fun j => (inv_con hk (hX _) (hrj _) (hEj j)).2) (inv_con hk hx hr hE).2
          (fun j => ((hgX _).2.2 (hrj _)).2 (hEj j)) ((hgx.2.2 hr).2 hE)

end IGBlueprint.Lib.N8_4Fin
