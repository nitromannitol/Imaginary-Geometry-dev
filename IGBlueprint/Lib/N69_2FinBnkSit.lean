import IGBlueprint.Lib.N69_2FinBnkCon
import IGBlueprint.Lib.N43_4Fin
import IGBlueprint.Lib.N65_4FinIHld

/-!
# Node 69.2, `BankStep`: the almost sure facts for the contacts

`hold_ae`: the contact rule at the stem. `low_stage`: at each real point off the changes the walks of the copies have a flow stage, or the readings after it are at most `-2`.
`low_near`: after the first copy the walks are off the near bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Wlk Tested LaunchE ev clean clean_valid exists_tested ae_launchE null_launchE)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Carried)
open IGBlueprint.Lib.N47_2Fin (side_valid side_sub permits_mono)
open IGBlueprint.Lib.N65_4Fin (Faced)

variable {K : ℝ} {w : Word} {u : ℂ} {z : ℕ → ℂ} {E : Set (Word × (Stage × HField))}

/-- **The contact rule at the stem**, almost surely. -/
theorem hold_ae (hK : narrow K) (hz : denseList hWin z) {v : ℂ} (hv : v ∈ H)
    (hH : ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld B.U) (γ : Ω → ι → Ray),
      SameField B (dual K) P z θ h γ → ∀ᵐ x ∂P, ∀ i j, ∀ w X G, (w, (X, G)) ∈ E →
        let a := Passage.ray B.U (z i) (γ x i) (dual K) (θ i)
        let b := Passage.ray B.U (z j) (γ x j) (dual K) (θ j)
        ∀ R q x₀ t s ρ σ, Faced (dual K) (θ j) (h x) w X G a b R q x₀ t s ρ σ → ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried R X.path b t r τ) :
    ∀ᵐ g ∂w.field K, StemHold E K w z v g := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  let z' : ℕ → ℂ := fun n => Nat.casesOn n v z
  have hz' : denseList hWin z' := by
    refine ⟨?_, hz.2.trans (closure_mono ?_)⟩
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact hv
      | succ n => exact hz.1 (mem_range_self n)
    · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
  obtain ⟨-, h1, h2, h3, -⟩ := N43_4Fin.same_field (θ := 0) hk hb hz'
  have hSF : SameField (.proper hWin (w.outerSteps K).mean) (dual K) (w.outerSteps K).law (fun i : ℕ × Side => z' i.1) (fun i => i.2.θ) id
      fun h i => halfRay (dual K) i.2.θ (w.outerSteps K) (z' i.1) h := ⟨hk, h1, h2, h3, fun i => (N43_4Fin.same_field (θ := i.2.θ) hk hb hz').2.2.2.2 i.1⟩
  have h4 := hH _ _ _ _ _ _ hSF
  rw [← N56_9Fin.out_law] at h4
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable h4] with g a1 j s w' X G hE
  exact a1 (0, .right) (j + 1, s) w' X G hE

/-- The walks of the copies have stages at real points. -/
def LowStage (E : Set (Word × (Stage × HField))) (K : ℝ) (a : Arrival) : Prop := ∀ i ≤ a.index.natAbs, ∀ s σ : Side, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y ∈ σ.ray,
  (wlkV K a i s).run t = realPt y → y ∉ (clean (stp a i)).changes → Stage0 E (dual K) s σ (ofV a i) (wlkV K a i s) t y ∨
    (clean (stp a i)).reading (dual K) s.θ σ y ≤ -2

/-- **The stages of the walks of the copies.** -/
theorem low_stage (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hE : MeasurableSet E) (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) :
    ∀ᵐ g ∂w.field K, (low K w u g).regularHit → LowStage E K (low K w u g) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨C, hC, -⟩ := N62_8Fin.exists_read_carrier hk.1
  obtain ⟨E', hE', hf', hT⟩ := exists_tested hk hC
  have hEE : MeasurableSet (E ∩ E') := hE.inter hE'
  have hff : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E ∩ E' := fun w hw => (hf w hw).and (hf' w hw)
  have key : ∀ (i : ℕ) (s : Side), ∀ᵐ g ∂w.field K, g ∈ Reg K w u → ∀ σ : Side, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y ∈ σ.ray,
      (wlkV K (low K w u g) (cpyN (low K w u g) i) s).run t = realPt y → y ∉ (clean (stp (low K w u g) (cpyN (low K w u g) i))).changes →
        Stage0 E (dual K) s σ (ofV (low K w u g) (cpyN (low K w u g) i)) (wlkV K (low K w u g) (cpyN (low K w u g) i) s) t y ∨
          (clean (stp (low K w u g) (cpyN (low K w u g) i))).reading (dual K) s.θ σ y ≤ -2 := fun i s => by
    obtain ⟨h1, h2, κ, h⟩ := low_rdm (w := w) hK hu i
    refine (ae_restrict_iff'₀ h1).1 ?_
    have hG : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (stp (low K w u g) (cpyN (low K w u g) i)).permits (dual K) [ev s] := h2.mono fun g h =>
      permits_mono (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)) (side_sub s)
    have h3 := ae_all_iff.2 fun n => h.transfer (G := fun b => b.permits (dual K) [ev s])
      (q := fun b ω => LaunchE (dual K) (E ∩ E') [ev s] (Outward.atStage (dual K) b [ev s] ω n)) hG
      (fun b hb hp => (ae_launchE hk hb (side_valid s) hp hEE hff).mono fun g a => a n) (null_launchE hEE (h.run hk (side_valid s) hG n).1)
    filter_upwards [h3, h.path hk (side_valid s) hG, h.valid] with g a1 a2 a3 σ t ht y hy hyt hyc
    obtain ⟨c, N, hW, hS⟩ := own_wlk hk a3 (fun v X g h => hT v X g h.2) a2 a1
    exact stage_or hW (fun n hd hr => (hS n hd hr).1) (clean_valid a3) ht hyt (by rw [sub_zero]; exact hy) hyc
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with g h hr i hi s
  have h1 := h i s hr
  rwa [show cpyN (low K w u g) i = i from min_eq_left hi] at h1

/-- After the first copy the walks are off the near bank. -/
def LowNear (K : ℝ) (a : Arrival) : Prop := ∀ i ≤ a.index.natAbs, 0 < i → ∀ s : Side, ∀ y ∈ uIcc a.seam (srcV a i), ∀ p ∈ (wlkV K a i s).trace,
  Rm a i p = realPt y → y = srcV a i

/-- **After the first copy the walks are off the near bank** (`N69_3Fin.copy_near` for the walks). -/
theorem walk_near {a : Arrival} {i : ℕ} (hK : 4 < K) (hk : a.k = dual K) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam)
    (h0 : 0 < i) (hi : i ≤ a.index.natAbs) (s : Side) {h : HField} (hP : N42_1Fin.Path (dual K) (stp a i) [ev s] h)
    (n : ℕ) : ∀ y ∈ uIcc a.seam (srcV a i), ∀ p ∈ (Outward.atStage (dual K) (stp a i) [ev s] h n).state.past.trace, Rm a i p = realPt y → y = srcV a i := by
  have hfl := N47_2Fin.dual_flowing hK
  have hg := gap_ne (i := i) hz.mid
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hm0 : a.index ≠ 0 := fun h => by rw [h] at hi; simp at hi; omega
  intro y hy p hpt he
  by_contra hne
  rcases N7_3Fin.closed_cases ((hP.st n).tame.sub hpt) with h1 | rfl | ⟨x, rfl⟩
  · obtain ⟨ζ, hζ, rfl⟩ := h1
    have hM := Rm_mob (a := a) (i := i) hg
    have h2 := (mob_conf hM).maps hζ
    rw [(hM.at hζ).1] at he
    have h3 : localCoord (Rm a i) ζ = (y : ℂ) := OnePoint.coe_injective he
    rw [h3] at h2
    exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < ((y : ℝ) : ℂ).im from h2))
  · by_cases hl : i = a.index.natAbs
    · rw [show Rm a i pole = pole by unfold Rm; rw [ite_eq_left hl]; rfl] at he
      exact OnePoint.coe_ne_infty _ he.symm
    · rw [Rm_pole hl] at he
      obtain rfl := N7_3Fin.realPt_inj he
      unfold srcV clsV at hy
      rw [ite_eq_right h0.ne'] at hy
      rcases lt_or_gt_of_ne hm0 with hs | hs
      · rw [ite_eq_left hs, ite_eq_left hs, uIcc_of_le hm.2.le] at hy
        linarith [hy.1]
      · rw [ite_eq_right (not_lt.2 hs.le), ite_eq_right (not_lt.2 hs.le), uIcc_of_ge hm.1.le] at hy
        linarith [hy.2]
  · obtain ⟨hf, rfl⟩ := fin_of he
    obtain ⟨h2, h3⟩ := N69_3Fin.near_im hz h0 hi hf hy hne
    refine N69_3Fin.off_bank (s := N69_3Fin.nbk a) (Y := x) (E := ((stp a i).changes : Set ℝ)) hfl (fun j hj j' hj' => ?_) hP (Finset.finite_toSet _)
      (fun y' h4 h5 h6 j hj => ?_) n x h2 le_rfl hpt
    · rw [List.mem_singleton.1 hj, List.mem_singleton.1 hj', sub_self, abs_zero]; exact Real.pi_pos.le
    · obtain ⟨h7, h8, h9⟩ := h3 y' h4 h6
      have h11 : |j.θ| ≤ π / 2 := by
        have hπ := Real.pi_pos
        rw [List.mem_singleton.1 hj, abs_le]
        show -(π / 2) ≤ s.θ ∧ s.θ ≤ π / 2
        cases s <;> simp only [Side.θ, Side.sign] <;> constructor <;> linarith
      have h10 := N69_3Fin.near_read (hk ▸ hfl) hθ hz h0 hi h7 h8 h9 h5 h11
      rw [hk] at h10
      refine le_trans ?_ h10
      unfold avoid; linarith [hfl.2]

theorem low_near (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, (low K w u g).regularHit → LowNear K (low K w u g) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hk := N47_2Fin.dual_flowing hK.1
  have key : ∀ (i : ℕ) (s : Side), ∀ᵐ g ∂w.field K, g ∈ Reg K w u → 0 < cpyN (low K w u g) i → ∀ y ∈ uIcc (low K w u g).seam (srcV (low K w u g) (cpyN (low K w u g) i)),
      ∀ p ∈ (wlkV K (low K w u g) (cpyN (low K w u g) i) s).trace, Rm (low K w u g) (cpyN (low K w u g) i) p = realPt y →
        y = srcV (low K w u g) (cpyN (low K w u g) i) := fun i s => by
    obtain ⟨h1, h2, κ, h⟩ := low_rdm (w := w) hK hu i
    refine (ae_restrict_iff'₀ h1).1 ?_
    have hG : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (stp (low K w u g) (cpyN (low K w u g) i)).permits (dual K) [ev s] := h2.mono fun g h =>
      permits_mono (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)) (side_sub s)
    filter_upwards [h.path hk (side_valid s) hG, h2] with g a2 a3 h0
    exact walk_near hK.1 rfl (by show Side.right.θ + π - π = _; ring) a3.slit h0 (min_le_right _ _) s a2 _
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with g h hr i hi h0 s
  have h1 := h i s hr
  rw [show cpyN (low K w u g) i = i from min_eq_left hi] at h1
  exact h1 h0

end IGBlueprint.Lib.N69_2Fin
