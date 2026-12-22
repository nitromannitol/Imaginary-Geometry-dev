import IGBlueprint.Lib.N30_1FinKoebeSetupRings
import IGBlueprint.Lib.N30_1FinKoebeRiemann
import IGBlueprint.Lib.N30_1FinKoebeBound

/-!
# The iteration in the proof of Koebe's theorem exists (`GoalSetup`)

`exists_seq` is the recursion on the step. The composed map after any number of steps is univalent
and normalized off the first holes, so `GoalBound` applies to it directly (`bound_of_uni`); this
gives one radius for all steps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N30_1FinKoebe

variable {n : ℕ}

theorem nontrivial_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) : (closedBall c r).Nontrivial := by
  refine ⟨c, mem_closedBall_self hr.le, c + r * 1, ?_, fun h => ?_⟩
  · rw [mem_closedBall, norm_aff hr, norm_one, mul_one]
  · have h1 := norm_aff (c := c) (ζ := 1) hr
    rw [← h, dist_self, norm_one, mul_one] at h1
    exact hr.ne h1

/-- **The recursion**: one hole after the other is mapped to a round disc. -/
theorem exists_seq (hG : GoalRiemann) [NeZero n] {K₀ : Fin n → Set ℂ} (h0 : Config K₀) :
    ∃ (K : ℕ → Fin n → Set ℂ) (c : ℕ → ℂ) (r : ℕ → ℝ) (h g : ℕ → ℂ → ℂ), K 0 = K₀ ∧
      ∀ i, Config (K i) ∧ 0 < r i ∧
        Iso (K i (sg n i)) (closedBall (c i) (r i)) (h i) (g i) ∧
        K (i + 1) = nxt (K i) (sg n i) (h i) (closedBall (c i) (r i)) := by
  have key : ∀ (S : {K : Fin n → Set ℂ // Config K}) (j : Fin n),
      ∃ (c : ℂ) (r : ℝ) (f g : ℂ → ℂ), 0 < r ∧ Iso (S.1 j) (closedBall c r) f g := fun S j =>
    riemann_iso hG (S.2.comp j) (S.2.conn j) (S.2.nt j) (conn_compl_of_config S.2 j)
  choose c r f g hr hi using key
  let S : ℕ → {K : Fin n → Set ℂ // Config K} := fun i => Nat.rec ⟨K₀, h0⟩
    (fun i S => ⟨nxt S.1 (sg n i) (f S (sg n i)) (closedBall (c S (sg n i)) (r S (sg n i))),
      S.2.step (hi S _) (isConnected_closedBall (hr S _).le) (nontrivial_closedBall _ (hr S _))⟩) i
  exact ⟨fun i => (S i).1, fun i => c (S i) (sg n i), fun i => r (S i) (sg n i),
    fun i => f (S i) (sg n i), fun i => g (S i) (sg n i), rfl,
    fun i => ⟨(S i).2, hr _ _, hi _ _, rfl⟩⟩

/-- Bounds for a normalized univalent map which depend only on the size of the omitted set. -/
theorem bound_of_uni {C R : ℝ} {A : Set ℂ} {f : ℂ → ℂ} (hR : 0 < R)
    (hC : ∀ f : ℂ → ℂ, Uni (closedBall 0 R) f → ∀ z, 2 * R ≤ ‖z‖ → ‖f z - z‖ ≤ C * R)
    (hA : IsClosed A) (hs : A ⊆ closedBall 0 R) (hf : Uni A f) :
    (∀ x, 2 * R ≤ ‖x‖ → ‖f x - x‖ ≤ C * R) ∧
      (∀ x ∈ Aᶜ, ‖x‖ ≤ 2 * R → ‖f x‖ ≤ 2 * R + C * R) ∧
      ∀ w, w ∉ f '' Aᶜ → ‖w‖ ≤ 2 * R + C * R := by
  have hs' : (closedBall (0 : ℂ) R)ᶜ ⊆ Aᶜ := compl_subset_compl.2 hs
  have h1 := hC f ⟨hf.diff.mono hs', hf.inj.mono hs', hf.inf⟩
  have hm : {z : ℂ | 2 * R ≤ ‖z‖} ⊆ Aᶜ := fun z hz => hs' fun h2 => by
    have h3 : 2 * R ≤ ‖z‖ := hz
    rw [mem_closedBall_zero_iff] at h2
    linarith
  have hm' : {z : ℂ | 2 * R < ‖z‖} ⊆ {z : ℂ | 2 * R ≤ ‖z‖} := fun z hz =>
    mem_ofPred.2 (le_of_lt (mem_ofPred.1 hz))
  have hc := cover_inf (f := f) (M := 2 * R) (D := C * R) (hf.diff.continuousOn.mono hm)
    (QuantumZipper.CA.isOpen_image_of_injOn hA.isOpen_compl hf.diff hf.inj
      (isOpen_lt continuous_const continuous_norm) (hm'.trans hm)) h1
  refine ⟨h1, fun x hx hx2 => ?_, fun w hw => ?_⟩
  · by_contra! h2
    obtain ⟨y, hy, e⟩ := hc (mem_ofPred.2 h2)
    have := hf.inj (hm (hm' hy)) hx e
    exact absurd hx2 (not_le.2 (this ▸ mem_ofPred.1 hy))
  · by_contra! h2
    exact hw (image_mono (hm'.trans hm) (hc (mem_ofPred.2 h2)))

/-- The composed maps are bijections of the domains, normalized at infinity. -/
theorem it_spec [NeZero n] {K : ℕ → Fin n → Set ℂ} {c : ℕ → ℂ} {r : ℕ → ℝ} {h g : ℕ → ℂ → ℂ}
    (hs : ∀ i, Config (K i) ∧ 0 < r i ∧
        Iso (K i (sg n i)) (closedBall (c i) (r i)) (h i) (g i) ∧
        K (i + 1) = nxt (K i) (sg n i) (h i) (closedBall (c i) (r i))) (i : ℕ) :
    BijOn (it h i) (dom (K 0)) (dom (K i)) ∧ Uni (⋃ j, K 0 j) (it h i) := by
  induction i with
  | zero =>
    refine ⟨bijOn_id _, differentiableOn_id, injOn_id _, ?_⟩
    simp only [it, id, sub_self]
    exact tendsto_const_nhds
  | succ i ih =>
    obtain ⟨hK, -, hi, e⟩ := hs i
    have hb : BijOn (it h (i + 1)) (dom (K 0)) (dom (K (i + 1))) := by
      rw [e]
      exact (bijOn_dom_nxt hK hi).comp ih.1
    refine ⟨hb, ?_, hb.injOn, ?_⟩
    · exact (hi.df.mono (dom_sub (K i) _)).comp ih.2.diff ih.1.mapsTo
    · have h1 := (hi.nf.comp (tendsto_cobounded ih.2.inf)).add ih.2.inf
      rw [add_zero] at h1
      refine h1.congr fun z => ?_
      simp only [Function.comp, it]
      ring

/-- **The iteration exists.** -/
theorem goalSetup : GoalRiemann → GoalBound → GoalSetup := by
  intro hG hB n _ K₀ h0
  obtain ⟨C, hC, hCb⟩ := hB
  obtain ⟨K, c, r, h, g, rfl, hs⟩ := exists_seq hG h0
  obtain ⟨q, ψ, hψ, hψb⟩ := exists_rings hG h0
  -- one ball for the first holes and rings
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ j, K 0 j ∪ ψ j '' Ann 1 q ⊆ closedBall 0 T := by
    obtain ⟨T, hT⟩ := (Bornology.isBounded_iUnion.2 fun j =>
      (h0.comp j).isBounded.union (hψb j)).subset_closedBall (0 : ℂ)
    exact ⟨T, fun j => (subset_iUnion (fun j => K 0 j ∪ ψ j '' Ann 1 q) j).trans hT⟩
  set S := max T 1 with hS
  have hS1 : 1 ≤ S := le_max_right _ _
  have hS0 : 0 < S := one_pos.trans_le hS1
  have hTS : ∀ j, K 0 j ∪ ψ j '' Ann 1 q ⊆ closedBall 0 S := fun j =>
    (hT j).trans (closedBall_subset_closedBall (le_max_left _ _))
  have hdom : ∀ j, ψ j '' Ann 1 q ⊆ dom (K 0) := fun j x hx => mem_dom.2 fun l hl => by
    by_cases e : j = l
    · subst e; exact (hψ.ring j).disj.le_bot ⟨hx, hl⟩
    · exact (hψ.off j l e).le_bot ⟨hx, hl⟩
  have hit := it_spec hs
  have hbd := fun i => bound_of_uni (C := C) hS0 (fun f hf => hCb S f hS0 hf)
    (isClosed_iUnion_of_finite fun j => (h0.comp j).isClosed)
    (iUnion_subset fun j => subset_union_left.trans (hTS j)) (hit i).2
  have hCS : 0 < C * S := mul_pos hC hS0
  refine ⟨K, q, (C + 4) * S, ψ, c, r, h, rfl, fun i => (hs i).1, fun i => (hs i).2.1,
    fun i => (hs i).2.2.1.uni, fun i => (hs i).2.2.1.bijOn, fun i => ?_, fun i j e => ?_,
    fun i => ?_, fun i => (hit i).1, fun i => (hit i).2, by nlinarith, fun i j => ?_,
    fun i x hx => ?_⟩
  · rw [(hs i).2.2.2, nxt_self]
  · rw [(hs i).2.2.2, nxt_ne _ _ _ e]
  · induction i with
    | zero => exact hψ
    | succ i ih =>
      rw [(hs i).2.2.2]
      exact ih.step (hs i).2.2.1
  · have hlt : 2 * S + C * S < (C + 4) * S := by linarith
    rintro w (hw | ⟨ζ, hζ, rfl⟩)
    · refine mem_ball_zero_iff.2 (((hbd i).2.2 w fun h1 => ?_).trans_lt hlt)
      have h2 : w ∈ dom (K i) := (hit i).1.image_eq ▸ h1
      exact mem_dom.1 h2 j hw
    · have h1 := mem_image_of_mem (ψ j) hζ
      have h2 := mem_closedBall_zero_iff.1 (hTS j (Or.inr h1))
      exact mem_ball_zero_iff.2
        (((hbd i).2.1 _ (hdom j h1) (h2.trans (by linarith))).trans_lt hlt)
  · rcases le_total (2 * S) ‖x‖ with h1 | h1
    · exact ((hbd i).1 x h1).trans (by linarith)
    · have h2 := (hbd i).2.1 x hx h1
      linarith [norm_sub_le (it h i x) x]

/-- `GoalSetup` without hypotheses. -/
theorem goalSetup_holds : GoalSetup := goalSetup goalRiemann goalBound

end IGBlueprint.Lib.N30_1FinKoebe
