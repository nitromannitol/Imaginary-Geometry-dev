import IGBlueprint.Lib.N40_3FinPerStp
import IGBlueprint.Lib.N40_3FinRecEnd

/-!
# Node 40.3: the state of a run at a stop after its last change

`ends_before`: countably many measurable pairs describe the run at its end, one of them at a time before any time which comes
after all changes. `stop_data`: at a plane stop after the last change the pair (state, path after the stop, field) avoids a
given null set, and the runs with one more change at this stop are described by the pairs after the change.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K θ₀ : ℝ} {v : List (PlaneStop × ℝ)} {T : PlaneStop}

theorem runF_snoc {j : PlaneStop × ℝ} {g : PlaneField} :
    runF F ⟨θ₀, v ++ [j]⟩ p g = stepF F p g (runF F ⟨θ₀, v⟩ p g) j := by
  unfold runF; simp

theorem stages_ne {g : PlaneField} (hv : v ≠ []) (hd : (runF F ⟨θ₀, v⟩ p g).done = false) :
    (runF F ⟨θ₀, v⟩ p g).stages ≠ [] := by
  rcases List.eq_nil_or_concat v with rfl | ⟨w, j, rfl⟩
  · exact absurd rfl hv
  · rw [List.concat_eq_append, runF_snoc] at hd ⊢
    unfold stepF at hd ⊢
    split_ifs at hd ⊢ with h1
    · rw [h1] at hd; simp at hd
    · rcases h2 : j.1 (runF F ⟨θ₀, w⟩ p g).stages (runF F ⟨θ₀, w⟩ p g).e with _ | s
      · rw [h2] at hd; simp at hd
      · simp [changeF]

/-- **The run at its end, seen from early times.** -/
theorem ends_before (hp : p.sector K) (hF : Choice p F) (hu : (⟨θ₀, v⟩ : StrictPlan).valid) :
    ∃ (κ : Type) (_ : Countable κ) (W : κ → End p (WPField p.r)),
      (∀ k N, Nul p (W k).S (W k).j N → ∀ᵐ x ∂wpField p.r, (W k).X x ∉ N) ∧
      ∀ᵐ x ∂wpField p.r, (runF F ⟨θ₀, v⟩ p x.rep).done = false → ∀ s,
        (∀ i ∈ (runF F ⟨θ₀, v⟩ p x.rep).stages, i.2 < s) → ∃ k,
          Inv F p x.rep (W k).S (W k).j (W k).θ (runF F ⟨θ₀, v⟩ p x.rep) ((W k).X x) ∧ ((W k).X x).1.2.2.1 < s := by
  by_cases hv : v = []
  · subst hv
    have hX (n : ℕ) : AEMeasurable (startP p θ₀ n) (wpField p.r) :=
      (startMeasPart K p θ₀ n hp hu.1).1.prodMk (startMeasPart K p θ₀ n hp hu.1).2
    refine ⟨ℕ, inferInstance, fun n => ⟨_, _, _, (hX n).mk _, univ, stage_one (p := p) hu.1, by simp [turnSum],
      (hX n).measurable_mk, .univ⟩, fun n N hN => ?_, ?_⟩
    · filter_upwards [(startPart K p θ₀ F n hp hu.1 hF).1 N hN, (hX n).ae_eq_mk] with x h3 h4
      show (hX n).mk _ x ∉ N
      rw [← h4]; exact h3
    · filter_upwards [start_inv hp hu.1 hF, ae_all_iff.2 fun n => (hX n).ae_eq_mk] with x h1 h4 _ s _
      obtain ⟨n, hn⟩ := exists_nat_gt (-s)
      refine ⟨n, ?_, ?_⟩
      · show Inv F p x.rep _ _ _ _ ((hX n).mk _ x)
        rw [← h4 n]; exact h1 n
      · show ((hX n).mk _ x).1.2.2.1 < s
        rw [← h4 n]
        show -(n : ℝ) < s
        linarith
  · obtain ⟨κ, hκ, W, hW, h0⟩ := run_ends hp hF hu
    refine ⟨κ, hκ, W, hW, ?_⟩
    filter_upwards [h0] with x ⟨⟨k, hk⟩, h1⟩ hd s hs
    obtain ⟨h2, h3⟩ := h1 k hk
    refine ⟨k, h2, ?_⟩
    obtain ⟨i, hi, h4⟩ := h3 (h2.stages ▸ stages_ne hv hd)
    rw [← h4]
    exact hs i (h2.stages ▸ hi)

/-- **The run at a stop after its last change.** -/
theorem stop_data (hp : p.sector K) (hF : Choice p F) (hu : (⟨θ₀, v⟩ : StrictPlan).valid) (hT : T.valid) {Θ : Set ℝ}
    (hΘc : Θ.Countable) (hΘ : Θ ⊆ strictAngles) {M : List (ℝ × ℤ) → ℕ → ℝ → Set (St × DiskPair)}
    (hM : ∀ S j θ, N40_2Rep.Stage p S j θ → Nul3 p S j (M S j θ)) :
    ∀ᵐ x ∂wpField p.r, (runF F ⟨θ₀, v⟩ p x.rep).done = false → ∀ s,
      T (runF F ⟨θ₀, v⟩ p x.rep).stages (runF F ⟨θ₀, v⟩ p x.rep).e = some s →
      ∃ (S : List (ℝ × ℤ)) (j : ℕ) (θ : ℝ) (X : St × DiskField) (v' : ℝ≥0), N40_2Rep.Stage p S j θ ∧
        Inv F p x.rep S j θ (runF F ⟨θ₀, v⟩ p x.rep) X ∧ X.1.2.2.1 + v' = s ∧
        (ctS S j v' X.1 (rd F X), ctD p v' (rd F X, X.2)) ∉ M S j θ ∧
        ∀ θ' ∈ Θ, ∃ X' : St × DiskField, X'.1 = nxt S j (dlt p θ θ') θ X.1 (rd F X) v' ∧
          X'.2 = shift ((rd F X).rechart p.a p.σ p.b v' X.2) ((θ' - θ) * p.σ) ∧
          Inv F p x.rep (turnS S (dlt p θ θ')) (j + 1) θ' (changeF F (runF F ⟨θ₀, v⟩ p x.rep) p x.rep s θ') X' := by
  obtain ⟨κ, hκ, W, hW, h0⟩ := ends_before hp hF hu
  have hr := reads _ hT
  have := hΘc.to_subtype
  have hq : 0 < p.q := hp.2.2.1.1
  have hStp (k : κ) (n : ℕ) : Stp p (W k).S (W k).j (stopT (rdH T hT) (rdE T hT) (W k).j n) :=
    ⟨measurable_stopT (Y := Prod.fst) (D := Prod.snd) hr n measurable_fst measurable_snd, fun y e hy =>
      stopT_stop hT hr hy (W k).stage.shp.lt n ((W k).stage.ae_from hp hy.shp hy.ord)⟩
  have h1 : ∀ᵐ x ∂wpField p.r, ∀ (k : κ) (n : ℕ),
      after F (cutV p (W k).S (W k).j (stopT (rdH T hT) (rdE T hT) (W k).j n)) ((W k).X x) ∉ M (W k).S (W k).j (W k).θ :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun n =>
      after_null hp hF (W k) (hW k) (cutm_stop hp (W k).stage (hStp k n)) (hM _ _ _ (W k).stage)
  have h2 : ∀ᵐ x ∂wpField p.r, ∀ (k : κ) (n : ℕ) (θ' : Θ),
      nxP F p (W k).S (W k).j (W k).θ ⟨(T, θ'), hT, hΘ θ'.2⟩ n ((W k).X x) ∉
        badF F (turnS (W k).S (dlt p (W k).θ θ')) ((W k).j + 1) ∪ fillN p :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun n => ae_all_iff.2 fun θ' =>
      hW k _ (step_null hT hr hF hp (W k).stage θ' n (nul_ok hp hF _ _ _ ((W k).stage.next (hΘ θ'.2))))
  filter_upwards [h0, h1, h2] with x h0 h1 h2 hd s hs
  obtain ⟨k, hI, hlt⟩ := h0 hd s fun i hi => hT.2.1 _ _ _ hs i hi
  set c := runF F ⟨θ₀, v⟩ p x.rep
  set X := (W k).X x
  set n := ⌈s - X.1.2.2.1⌉₊
  have hn : s ≤ X.1.2.2.1 + n := by linarith [Nat.le_ceil (s - X.1.2.2.1)]
  have hrd : radC (rd F X) = rd F X := radC_of_mem hI.ok.frm.reg.cont
  have ht' : T X.1.2.2.2.1 (glued (W k).j c.e X.1.2.2.1 (rd F X)) = some s := by rw [hI.ext, ← hI.stages]; exact hs
  have h3 := stopT_eq hr hI.held (W k).stage.shp.lt hI.ok.frm ht' hlt hn
  refine ⟨(W k).S, (W k).j, (W k).θ, X, _, (W k).stage, hI, h3, ?_, fun θ' hθ' => ?_⟩
  · have h4 := h1 k n
    unfold after cutV at h4
    have hrd' : radC (rd F ((W k).X x)) = rd F ((W k).X x) := hrd
    simp only [hrd'] at h4
    exact h4
  · obtain ⟨v', e0, e1, e2, e3⟩ := hI.change (W k).stage ⟨(T, θ'), hT, hΘ hθ'⟩ hs hlt hn (B := fun S j => badF F S j ∪ fillN p)
      (fun _ _ => subset_rfl) (h2 k n ⟨θ', hθ'⟩)
    have : v' = stopT (rdH T hT) (rdE T hT) (W k).j n X.1 (rd F X) := by
      have := e0.trans h3.symm
      exact NNReal.coe_injective (by linarith)
    rw [← this]
    exact ⟨_, e1, e2, e3⟩

end IGBlueprint.Lib.N40_3Fin
