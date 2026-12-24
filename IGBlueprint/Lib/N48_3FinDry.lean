import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N31_5Fin

/-!
# Node 48.3, `DriveStep`: opposite rays have no common continuum

`arcs_meet`: a moving point which stays on two arcs shows a common piece of them. `opp_rays` (31.5): two rays of one field from interior
seeds whose angles differ by `π` have no common continuum.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N28_2Fin (LocArc Fol arc arc_of_fol arc_back neg)

theorem inv_cont {α F : ℝ → ℂ} {q₁ q₂ : ℝ} {S : Set ℝ} (hc : ContinuousOn α (Icc q₁ q₂)) (hi : InjOn α (Icc q₁ q₂)) (hF : ContinuousOn F S)
    (h : ∀ x ∈ S, F x ∈ α '' Icc q₁ q₂) : ∃ τ : ℝ → ℝ, ContinuousOn τ S ∧ MapsTo τ S (Icc q₁ q₂) ∧ ∀ x ∈ S, α (τ x) = F x := by
  classical
  choose! τ h1 h2 using h
  refine ⟨τ, ?_, h1, h2⟩
  have he : IsClosedEmbedding ((Icc q₁ q₂).domRestrict α) :=
    (continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding (injOn_iff_injective.1 hi)
  set g : S → Icc q₁ q₂ := fun x => ⟨τ x, h1 x x.2⟩ with hg
  have h3 : Continuous g := by
    rw [he.isEmbedding.continuous_iff]
    have : (Icc q₁ q₂).domRestrict α ∘ g = S.domRestrict F := funext fun x => h2 x x.2
    rw [this]; exact continuousOn_iff_continuous_domRestrict.1 hF
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h3)

/-- **A moving point on two arcs** shows a common piece. -/
theorem arcs_meet {α β F : ℝ → ℂ} {y₁ y₂ q₁ q₂ p₁ p₂ : ℝ} (hF : ContinuousOn F (Icc y₁ y₂)) {x x' : ℝ} (hx : x ∈ Icc y₁ y₂)
    (hx' : x' ∈ Icc y₁ y₂) (hne : F x ≠ F x') (ac : ContinuousOn α (Icc q₁ q₂)) (ai : InjOn α (Icc q₁ q₂)) (bc : ContinuousOn β (Icc p₁ p₂))
    (bi : InjOn β (Icc p₁ p₂)) (h1 : ∀ x ∈ Icc y₁ y₂, F x ∈ α '' Icc q₁ q₂) (h2 : ∀ x ∈ Icc y₁ y₂, F x ∈ β '' Icc p₁ p₂) :
    ∃ s ∈ Icc q₁ q₂, ∃ u ∈ Icc q₁ q₂, ∃ t ∈ Icc p₁ p₂, ∃ v ∈ Icc p₁ p₂, s < u ∧ t ≠ v ∧ arc α s u = arc β t v := by
  obtain ⟨τ, c1, m1, e1⟩ := inv_cont ac ai hF h1
  have hτ : τ x ≠ τ x' := fun e => hne (by rw [← e1 x hx, ← e1 x' hx', e])
  obtain ⟨s, u, hs, hu, hsu, hsub⟩ : ∃ s u, s ∈ Icc q₁ q₂ ∧ u ∈ Icc q₁ q₂ ∧ s < u ∧ Icc s u ⊆ τ '' Icc y₁ y₂ := by
    have hp : (τ '' Icc y₁ y₂).OrdConnected := (isPreconnected_Icc.image τ c1).ordConnected
    rcases lt_or_gt_of_ne hτ with h | h
    · exact ⟨_, _, m1 hx, m1 hx', h, hp.out ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩⟩
    · exact ⟨_, _, m1 hx', m1 hx, h, hp.out ⟨x', hx', rfl⟩ ⟨x, hx, rfl⟩⟩
  have hI : Icc s u ⊆ Icc q₁ q₂ := Icc_subset_Icc hs.1 hu.2
  obtain ⟨σ, c2, m2, e2⟩ := inv_cont bc bi (ac.mono hI) fun r hr => by
    obtain ⟨y, hy, hyr⟩ := hsub hr
    rw [← hyr, e1 y hy]; exact h2 y hy
  have hinj : InjOn σ (Icc s u) := fun r hr r' hr' e => ai (hI hr) (hI hr') (by rw [← e2 r hr, ← e2 r' hr', e])
  have ls : s ∈ Icc s u := left_mem_Icc.2 hsu.le
  have lu : u ∈ Icc s u := right_mem_Icc.2 hsu.le
  refine ⟨s, hs, u, hu, σ s, m2 ls, σ u, m2 lu, hsu, fun e => hsu.ne (hinj ls lu e), ?_⟩
  rcases c2.strictMonoOn_of_injOn_Icc' hsu.le hinj with hm | hm
  · exact arc_of_fol hsu (ac.mono hI) (bc.mono (Icc_subset_Icc (m2 ls).1 (m2 lu).2)) ⟨c2, hm, e2⟩
  · have h3 : arc α s u = arc (neg β) (-σ s) (-σ u) :=
      arc_of_fol (σ := fun r => -σ r) hsu (ac.mono hI) (bc.comp continuousOn_neg fun r hr => ⟨by linarith [hr.2, (m2 lu).1], by linarith [hr.1, (m2 ls).2]⟩)
        ⟨c2.neg, fun r hr r' hr' h => neg_lt_neg (hm hr hr' h), fun r hr => by show β (- -σ r) = _; rw [neg_neg]; exact e2 r hr⟩
    rw [h3, ← arc_back]

/-- **Baire.** A moving point which stays in a countable union of closed sets stays for a while in one of them. -/
theorem stay_one {F : ℝ → ℂ} {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hF : ContinuousOn F (Icc x₁ x₂)) {ι : Type} [Countable ι] {A : ι → Set ℂ}
    (hA : ∀ j, IsClosed (A j)) (h : ∀ x ∈ Icc x₁ x₂, ∃ j, F x ∈ A j) :
    ∃ j y₁ y₂, y₁ < y₂ ∧ Icc y₁ y₂ ⊆ Icc x₁ x₂ ∧ ∀ x ∈ Icc y₁ y₂, F x ∈ A j := by
  set G : ℝ → ℂ := fun x => F (projIcc x₁ x₂ hx.le x) with hG
  have hGc : Continuous G := (continuousOn_iff_continuous_domRestrict.1 hF).comp continuous_projIcc
  have h1 := dense_iUnion_interior_of_closed (f := fun j => G ⁻¹' A j) (fun j => (hA j).preimage hGc)
    (eq_univ_of_forall fun x => by obtain ⟨j, hj⟩ := h _ (projIcc x₁ x₂ hx.le x).2; exact mem_iUnion.2 ⟨j, hj⟩)
  obtain ⟨c, hc, hc'⟩ := h1.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hx)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hc
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter isOpen_Ioo) c ⟨hj, hc'⟩
  have hb' : ∀ x ∈ Icc (c - ε / 2) (c + ε / 2), G x ∈ A j ∧ x ∈ Ioo x₁ x₂ := fun x hx => by
    have := hb (show x ∈ Metric.ball c ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact ⟨interior_subset (s := G ⁻¹' A j) this.1, this.2⟩
  refine ⟨j, c - ε / 2, c + ε / 2, by linarith, fun x hx' => Ioo_subset_Icc_self (hb' x hx').2, fun x hx' => ?_⟩
  have := (hb' x hx').1
  simp only [hG] at this
  rwa [projIcc_of_mem hx.le (Ioo_subset_Icc_self (hb' x hx').2)] at this

/-- The arcs of a path between rational times. -/
def seg (α : ℝ → ℂ) (L : Set ℝ) (w : ℂ) : Option (ℚ × ℚ) → Set ℂ
  | none => {w}
  | some q => {y | y ∈ α '' Icc (q.1 : ℝ) q.2 ∧ Icc (q.1 : ℝ) q.2 ⊆ L ∧ ContinuousOn α (Icc (q.1 : ℝ) q.2) ∧ InjOn α (Icc (q.1 : ℝ) q.2)}

theorem seg_closed (α : ℝ → ℂ) (L : Set ℝ) (w : ℂ) : ∀ j, IsClosed (seg α L w j)
  | none => isClosed_singleton
  | some q => by
    by_cases h : Icc (q.1 : ℝ) q.2 ⊆ L ∧ ContinuousOn α (Icc (q.1 : ℝ) q.2) ∧ InjOn α (Icc (q.1 : ℝ) q.2)
    · have : seg α L w (some q) = α '' Icc (q.1 : ℝ) q.2 := by ext y; exact ⟨fun hy => hy.1, fun hy => ⟨hy, h⟩⟩
      rw [this]; exact (isCompact_Icc.image_of_continuousOn h.2.1).isClosed
    · have : seg α L w (some q) = ∅ := eq_empty_of_forall_notMem fun y hy => h hy.2
      rw [this]; exact isClosed_empty

theorem seg_cover {α : ℝ → ℂ} {L : Set ℝ} (w : ℂ) (hL : IsOpen L) (h : ∀ t ∈ L, LocArc α t) {t : ℝ} (ht : t ∈ L) : ∃ j, α t ∈ seg α L w j := by
  obtain ⟨d, hd, hc, hi⟩ := h t ht
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 hL t ht
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show t - min d (e / 2) < t by have := lt_min hd (half_pos he); linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + min d (e / 2) by have := lt_min hd (half_pos he); linarith)
  have h1 : Icc (p : ℝ) q ⊆ Icc (t - d) (t + d) := Icc_subset_Icc (by linarith [min_le_left d (e / 2)]) (by linarith [min_le_left d (e / 2)])
  exact ⟨some (p, q), ⟨t, ⟨hp2.le, hq1.le⟩, rfl⟩, fun x hx => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, min_le_right d (e / 2)]), hc.mono h1, hi.mono h1⟩

variable {k θ φ : ℝ} {b : Steps} {z w : ℂ}

theorem ordinary (hk : flowing k) (hb : b.valid) (hz : z ∈ H) : ordinarySample b.law (.proper hWin b.mean) k z θ id (halfRay k θ b z) :=
  ⟨half_fits hb, ⟨aemeasurable_id, by
    rw [show (Background.proper hWin b.mean).law = b.law from ite_eq_right half_greenian.2.1]; exact Measure.map_id⟩, (version hk hb hz).2⟩

/-- The trace of the codes of a ray. -/
theorem code_pos {γ : Ray} (hf : N28_2Fin.Fine (around hWin z) γ) {n : ℕ} {y : ℂ} (hy : pt y ∈ (Ray.geometry hWin z γ n).trace) :
    y = z ∨ ∃ t ∈ Alive (around hWin z) γ, pos hWin z γ t = y := by
  obtain ⟨h, he⟩ := trk_fine hf n
  rw [he, Trk.crv, N15_3G1Cut.trace_ofRaw] at hy
  obtain ⟨u, hu⟩ := hy
  have h1 : ex h.raw u = pt y := by rw [ex_coe]; exact hu
  rcases u.2.1.eq_or_lt with h0 | h0
  · rw [← h0, h.at_zero] at h1; exact Or.inl (OnePoint.coe_injective h1).symm
  · obtain ⟨t, ht, e⟩ := Trk.exists_ti (T := Ray.endTime (around hWin z) γ n) u.2 h0
    rw [← e, h.at_ti ht] at h1
    exact Or.inr ⟨t, ⟨n, ht⟩, OnePoint.coe_injective h1⟩

/-- **Opposite rays have no common continuum.** -/
theorem opp_rays (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hw : w ∈ H) (hd : differentAngles θ φ) :
    ∀ᵐ h ∂b.law, ∀ (n m : ℕ) (F : ℝ → ℂ) (x₁ x₂ : ℝ), x₁ < x₂ → ContinuousOn F (Icc x₁ x₂) →
      (∀ y₁ y₂, y₁ < y₂ → Icc y₁ y₂ ⊆ Icc x₁ x₂ → ∀ c, ¬ ∀ x ∈ Icc y₁ y₂, F x = c) →
      ¬ ∀ x ∈ Icc x₁ x₂, pt (F x) ∈ (Ray.geometry hWin z (halfRay k θ b z h) n).trace ∧
        pt (F x) ∈ (Ray.geometry hWin w (halfRay k φ b w h) m).trace := by
  have hP := isProb_law hk hb
  filter_upwards [N31_5Fin.n31_5 b.law hP k θ φ hk (.proper hWin b.mean) (.proper hWin b.mean) z w id id _ _ (ordinary hk hb hz) (ordinary hk hb hw),
    ae_fine_half (θ := θ) hk hb hz, ae_fine_half (θ := φ) hk hb hw] with h h1 f1 f2 n m F x₁ x₂ hx hF hn hc
  have hS := h1.2 (sub_self _) hd
  have o1 := isOpen_alive f1
  have o2 := isOpen_alive f2
  obtain ⟨j, y₁, y₂, hy, hsub, hj⟩ := stay_one hx hF (seg_closed (Xr k θ b z h) (Lv k θ b z h) z) fun x hx => by
    rcases code_pos f1 (hc x hx).1 with h2 | ⟨t, ht, h2⟩
    · exact ⟨none, h2⟩
    · rw [← h2]; exact seg_cover z o1 (locArc_of_fine f1) ht
  obtain ⟨l, u₁, u₂, hu, hsub', hl⟩ := stay_one hy (hF.mono hsub) (seg_closed (Xr k φ b w h) (Lv k φ b w h) w) fun x hx => by
    rcases code_pos f2 (hc x (hsub hx)).2 with h2 | ⟨t, ht, h2⟩
    · exact ⟨none, h2⟩
    · rw [← h2]; exact seg_cover w o2 (locArc_of_fine f2) ht
  have hn' := hn u₁ u₂ hu (hsub'.trans hsub)
  have lu : u₁ ∈ Icc u₁ u₂ := left_mem_Icc.2 hu.le
  rcases j with _ | q
  · exact hn' z fun x hx => hj x (hsub' hx)
  rcases l with _ | p
  · exact hn' w fun x hx => hl x hx
  obtain ⟨-, a1, a2, a3⟩ := hj u₁ (hsub' lu)
  obtain ⟨-, b1, b2, b3⟩ := hl u₁ lu
  obtain ⟨x, hx1, hx2⟩ : ∃ x ∈ Icc u₁ u₂, F u₁ ≠ F x := by
    by_contra hcon
    push Not at hcon
    exact hn' (F u₁) fun x hx => (hcon x hx).symm
  obtain ⟨s, hs, u, hu', t, ht, v, hv, hsu, htv, he⟩ := arcs_meet (hF.mono (hsub'.trans hsub)) lu hx1 hx2 a2 a3 b2 b3
    (fun x hx => (hj x (hsub' hx)).1) (fun x hx => (hl x hx).1)
  refine hS ⟨s, a1 hs, u, a1 hu', t, b1 ht, v, b1 hv, hsu, htv, ?_⟩
  have key : ∀ {γ : Ray} {ζ ψ : ℝ} {o : ℂ} (_ : N28_2Fin.Fine (around hWin o) γ) {q q' : ℚ} (_ : Icc (q : ℝ) q' ⊆ Alive (around hWin o) γ) {s u : ℝ}
      (_ : s ∈ Icc (q : ℝ) q') (_ : u ∈ Icc (q : ℝ) q'), (Passage.ray hWin o γ k ψ).piece s u = arc (pos hWin o γ) s u := by
    intro γ ζ ψ o hf q q' hq s u hs hu
    refine N6_3.ofFun_congr fun r hr => congrArg pt (ray_pos_eq hf (hq ?_))
    have h1 := hr.1; have h2 := hr.2
    constructor
    · nlinarith [hs.1, hu.1]
    · nlinarith [hs.2, hu.2]
  exact (key (ζ := 0) f1 a1 hs hu').trans (he.trans (key (ζ := 0) f2 b1 ht hv).symm)

end IGBlueprint.Lib.N48_3Fin
