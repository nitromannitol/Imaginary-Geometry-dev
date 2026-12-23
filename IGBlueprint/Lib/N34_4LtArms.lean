import IGBlueprint.Lib.N34_4LtSides

/-! # Node 34.4: the order is read from the arms up to the exit corner

`W` is an open preconnected set, `u` and `v` are seeds in it. If in two samples the rays from `v` agree up to the
exit times, the rays from `u` agree up to the exit times, at these times the ray from `u` follows the ray from `v`,
and afterwards the ray from `v` does not come back to `W`, then `u` and `v` are in the same order in both samples. -/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin (World Lt Idx pth cv idx_unique tail_at)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-- The two paths run through the same points up to the times `s` and `t`. -/
def PastEq (x y : ℝ → ℂ) (s t : ℝ) : Prop := ∃ σ : Iic s ≃o Iic t, ∀ r : Iic s, y (σ r) = x r

theorem top_Iic {s t : ℝ} (σ : Iic s ≃o Iic t) : ((σ ⟨s, self_mem_Iic⟩ : Iic t) : ℝ) = t := by
  refine le_antisymm (σ ⟨s, self_mem_Iic⟩).2 ?_
  have h : σ.symm ⟨t, self_mem_Iic⟩ ≤ ⟨s, self_mem_Iic⟩ := (σ.symm ⟨t, self_mem_Iic⟩).2
  have h' := σ.monotone h
  rw [σ.apply_symm_apply] at h'
  exact h'

/-- Two logarithms of the same past differ by one period. -/
theorem past_turn {s t : ℝ} (σ : Iic s ≃o Iic t) {b c : ℝ → ℂ} (hb : Continuous b) (hc : Continuous c)
    (h : ∀ r : Iic s, Complex.exp (c (σ r)) = Complex.exp (b r)) :
    ∃ n : ℤ, ∀ r : Iic s, c (σ r) = b r + turn n := by
  have : PreconnectedSpace (Iic s) := Subtype.preconnectedSpace isPreconnected_Iic
  exact lifts_differ (X := Iic s) (f := fun r => c (σ r)) (g := fun r => b r)
    (hc.comp (continuous_subtype_val.comp σ.continuous)) (hb.comp continuous_subtype_val) h
    ⟨s, self_mem_Iic⟩

theorem turn_inj {m n : ℤ} (h : turn m = turn n) : m = n := by
  have := congrArg Complex.im h
  rw [turn_im', turn_im'] at this
  exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' this

/-- `idx_path`, with the limit of the lifted path at its start. -/
theorem idx_path_bot {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} (W : World k e e' S) {u v : ℂ} (hu : u ∈ S)
    (hv : v ∈ S) {c : ℤ} {i : Fin 2} (h : Idx e c u v i) :
    ∃ (a : ℂ) (b : ℝ → ℂ), Continuous b ∧ prj v b = pth e u ∧ a ∈ Gap (e v) c ∧
      Complex.exp a + v = u ∧ Tendsto b atBot (𝓝 a) ∧ ∀ s t, Mat (pth e u) (pth e v) s t →
        ∃ F : Ici s ≃o Ici t, ∀ r : Ici s, b r = line (e v) (c + (i.val : ℤ)) (F r) := by
  obtain ⟨l, hl, hT⟩ := h
  have hx := W.ridge hu
  obtain ⟨hb, hp⟩ := lift_path hx hl.lift
  have hz : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have h0 := hl.lift.val 0 hz
  rw [run_zero hx] at h0
  refine ⟨l 0, l ∘ ck hx, hb, hp, hl.gap, OnePoint.coe_injective h0, ?_,
    fun s t hm => tail_at (W.hub hv) hx hl.lift hm hT⟩
  have hck : Tendsto (ck hx) atBot (𝓝[Ico (0 : ℝ) 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => ⟨(ck_mem hx r).1.le, (ck_mem hx r).2⟩⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hm : min (ε / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hε) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    obtain ⟨q, hq⟩ := exists_ck hx hm
    filter_upwards [eventually_le_atBot q] with r hr
    have h1 := (ck_strictMono hx).monotone hr
    rw [hq] at h1
    rw [Real.dist_eq, sub_zero, abs_of_pos (ck_mem hx r).1]
    exact lt_of_le_of_lt (h1.trans (min_le_left _ _)) (half_lt_self hε)
  exact (hl.lift.cont 0 hz).tendsto.comp hck

/-- A point of the lifted open set is joined in it to a point far to the left. -/
theorem join_left {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W) {u v a : ℂ} (huW : u ∈ W) (hvW : v ∈ W)
    (huv : u ≠ v) (ha : Complex.exp a + v = u) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h : ℂ, JoinedIn {w | Complex.exp w + v ∈ W} a h ∧ h.re < Real.log ρ := by
  have hpc : IsPathConnected W := hWo.isConnected_iff_isPathConnected.1 ⟨⟨u, huW⟩, hWc⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn u huW v hvW
  have hγW : ∀ t, γ.extend t ∈ W := fun t => by
    have : γ.extend t ∈ range γ := by rw [← γ.extend_range]; exact mem_range_self t
    obtain ⟨x, hx⟩ := this
    rw [← hx]; exact hγ x
  set T : Set ℝ := {t | 0 ≤ t ∧ ‖γ.extend t - v‖ ≤ ρ / 2} with hT
  have hTc : IsClosed T := isClosed_Ici.inter
    (isClosed_le (γ.continuous_extend.sub continuous_const).norm continuous_const)
  have h1T : (1 : ℝ) ∈ T := ⟨zero_le_one, by rw [γ.extend_one, sub_self, norm_zero]; positivity⟩
  have hbd : BddBelow T := ⟨0, fun t ht => ht.1⟩
  have hτ : sInf T ∈ T := hTc.csInf_mem ⟨1, h1T⟩ hbd
  set τ := sInf T with hτd
  have before : ∀ t, 0 ≤ t → t < τ → ρ / 2 < ‖γ.extend t - v‖ := fun t h0 ht => by
    by_contra h
    exact absurd (csInf_le hbd (show t ∈ T from ⟨h0, not_lt.1 h⟩)) (not_le.2 ht)
  have hne : γ.extend τ - v ≠ 0 := by
    intro h
    rcases hτ.1.lt_or_eq with h0 | h0
    · have hc : ρ / 2 ≤ ‖γ.extend τ - v‖ := by
        have hsub : Ico 0 τ ⊆ {t | ρ / 2 ≤ ‖γ.extend t - v‖} := fun t ht => (before t ht.1 ht.2).le
        have hcl : IsClosed {t : ℝ | ρ / 2 ≤ ‖γ.extend t - v‖} :=
          isClosed_le continuous_const (γ.continuous_extend.sub continuous_const).norm
        have := closure_minimal hsub hcl
        rw [closure_Ico h0.ne] at this
        exact this ⟨h0.le, le_rfl⟩
      rw [h, norm_zero] at hc
      linarith
    · rw [← h0, γ.extend_zero] at h
      exact huv (sub_eq_zero.1 h)
  set g : ℝ → ℂ := fun t => γ.extend (min (max t 0) τ) - v with hg
  have gc : Continuous g :=
    (γ.continuous_extend.comp ((continuous_id.max continuous_const).min continuous_const)).sub continuous_const
  have g0 : ∀ t, g t ≠ 0 := fun t h => by
    rcases (min_le_right (max t 0) τ).lt_or_eq with hm | hm
    · have := before _ (le_min (le_max_right _ _) hτ.1) hm
      simp only [hg] at h
      rw [h, norm_zero] at this
      linarith
    · simp only [hg] at h
      rw [hm] at h
      exact hne h
  have gz : g 0 = u - v := by
    simp only [hg, max_self, min_eq_left hτ.1, γ.extend_zero]
  obtain ⟨L, hL, hL0, eL⟩ := lift_exists gc g0 0 a (by rw [gz, ← ha, add_sub_cancel_right])
  refine ⟨L τ, ?_, ?_⟩
  · refine JoinedIn.ofLine (f := fun x => L (x * τ)) (hL.comp (continuous_id.mul continuous_const)).continuousOn
      (by simp [hL0]) (by simp) ?_
    rintro _ ⟨x, -, rfl⟩
    show Complex.exp (L (x * τ)) + v ∈ W
    rw [eL]
    simp only [hg, sub_add_cancel]
    exact hγW _
  · have h1 : ‖Complex.exp (L τ)‖ ≤ ρ / 2 := by
      rw [eL]
      simp only [hg, max_eq_left hτ.1, min_self]
      exact hτ.2
    rw [Complex.norm_exp] at h1
    exact (Real.lt_log_iff_exp_lt hρ).2 (lt_of_le_of_lt h1 (half_lt_self hρ))

/-- **C1.** `W` is the open room, `u`, `v` seeds in it. Up to the times `s'`, `s` (exit corner) the rays of the two samples
are the same, from there on the ray from `u` follows the ray from `v` in each sample, and the ray from `v` does not come
back to `W`. Then the order is the same. -/
theorem lt_of_arms {k : ℝ} {S : Set ℂ} {e₁ e₁' e₂ e₂' : ℂ → PlaneRay} (W₁ : World k e₁ e₁' S) (W₂ : World k e₂ e₂' S)
    {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W) {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S) (huW : u ∈ W)
    (hvW : v ∈ W) {s s' t t' : ℝ} (pv : PastEq (pth e₁ v) (pth e₂ v) s t) (pu : PastEq (pth e₁ u) (pth e₂ u) s' t')
    (m₁ : Mat (pth e₁ u) (pth e₁ v) s' s) (m₂ : Mat (pth e₂ u) (pth e₂ v) t' t)
    (o₁ : ∀ r ≥ s, pth e₁ v r ∉ W) (o₂ : ∀ r ≥ t, pth e₂ v r ∉ W) : Lt e₁ u v ↔ Lt e₂ u v := by
  by_cases huv : u = v
  · exact ⟨fun h => absurd huv h.1, fun h => absurd huv h.1⟩
  obtain ⟨i₁, hi₁, hq₁⟩ := idx_unique W₁ hu hv huv 0
  obtain ⟨i₂, hi₂, hq₂⟩ := idx_unique W₂ hu hv huv 0
  suffices hi : i₁ = i₂ by
    subst hi
    refine ⟨fun h => ⟨huv, ?_⟩, fun h => ⟨huv, ?_⟩⟩
    · have := hq₁ 0 h.2
      rw [this]; exact hi₂
    · have := hq₂ 0 h.2
      rw [this]; exact hi₁
  obtain ⟨a₁, b₁, hb₁, hp₁, ha₁, hav₁, hl₁, ht₁⟩ := idx_path_bot W₁ hu hv hi₁
  obtain ⟨a₂, b₂, hb₂, hp₂, ha₂, hav₂, hl₂, ht₂⟩ := idx_path_bot W₂ hu hv hi₂
  have he₁ := W₁.nL v hv
  have he₂ := W₂.nL v hv
  obtain ⟨σ, hσ⟩ := pv
  obtain ⟨σ', hσ'⟩ := pu
  -- the walls of `v` in the two samples
  obtain ⟨n₀, hn₀⟩ := past_turn σ (b := line (e₁ v) 0) (c := line (e₂ v) 0) (properLine he₁ 0).cont
    (properLine he₂ 0).cont fun r => by
      have h1 := exp_line (v := v) he₁ 0 r
      have h2 := exp_line (v := v) he₂ 0 (σ r)
      have h3 : pos (e₂ v) v (σ r) = pos (e₁ v) v r := hσ r
      rw [h3, ← h1] at h2
      exact add_right_cancel h2
  have walls : ∀ (m : ℤ) (r : Iic s), line (e₂ v) (m - n₀) (σ r) = line (e₁ v) m r := by
    intro m r
    have h1 := line_turn (e₁ v) 0 m r
    have h2 := line_turn (e₂ v) 0 (m - n₀) (σ r)
    rw [zero_add] at h1 h2
    have h3 : turn (m - n₀) = turn m - turn n₀ := by unfold turn; push_cast; ring
    rw [h1, h2, hn₀ r, h3]
    ring
  -- the paths from `u`
  have eb₁ : ∀ r, Complex.exp (b₁ r) + v = pth e₁ u r := fun r => congrFun hp₁ r
  have eb₂ : ∀ r, Complex.exp (b₂ r) + v = pth e₂ u r := fun r => congrFun hp₂ r
  obtain ⟨k₀, hk₀⟩ := past_turn σ' hb₁ hb₂ fun r => by
    have h2 := eb₂ (σ' r)
    rw [hσ' r, ← eb₁] at h2
    exact add_right_cancel h2
  have ha : a₂ = a₁ + turn k₀ := by
    have h1 : Tendsto (fun r : Iic s' => b₂ (σ' r)) atBot (𝓝 a₂) :=
      (tendsto_comp_val_Iic_atBot.2 hl₂).comp σ'.tendsto_atBot
    have h2 : Tendsto (fun r : Iic s' => b₂ (σ' r)) atBot (𝓝 (a₁ + turn k₀)) :=
      ((tendsto_comp_val_Iic_atBot.2 hl₁).add_const (turn k₀)).congr fun r => (hk₀ r).symm
    exact tendsto_nhds_unique h1 h2
  -- the wall numbers
  have hidx : (i₂.val : ℤ) = i₁.val - n₀ + k₀ := by
    obtain ⟨F₁, hF₁⟩ := ht₁ s' s m₁
    obtain ⟨F₂, hF₂⟩ := ht₂ t' t m₂
    have h1 := hF₁ ⟨s', self_mem_Ici⟩
    have h2 := hF₂ ⟨t', self_mem_Ici⟩
    rw [iso_base, zero_add] at h1 h2
    have h3 := hk₀ ⟨s', self_mem_Iic⟩
    rw [top_Iic] at h3
    have h4 := walls i₁.val ⟨s, self_mem_Iic⟩
    rw [top_Iic] at h4
    have h5 := line_turn (e₂ v) (i₁.val - n₀) ((i₂.val : ℤ) - (i₁.val - n₀)) t
    have h6 := line_turn (e₂ v) (i₁.val - n₀) k₀ t
    rw [add_sub_cancel] at h5
    have h7 : line (e₂ v) (i₂.val) t = line (e₂ v) (i₁.val - n₀ + k₀) t := by
      rw [← h2, h3, h1, h6, h4]
    rw [h5, h6] at h7
    have := turn_inj (add_left_cancel h7)
    omega
  -- the point `a₁` is in the same gap in both samples
  set V : Set ℂ := {w | Complex.exp w + v ∈ W} with hV
  have hVo : IsOpen V := hWo.preimage (Complex.continuous_exp.add continuous_const)
  have haV : a₁ ∈ V := by
    show Complex.exp a₁ + v ∈ W
    rw [hav₁]; exact huW
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hWo v hvW
  obtain ⟨h, hjoin, hre⟩ := join_left hWo hWc huW hvW huv hav₁ hρ
  have far : ∀ (e : ℂ → PlaneRay) (he : Nice (e v)) (m : ℤ) (r : ℝ), pth e v r ∉ W →
      line (e v) m r ∉ V ∧ h.re < (line (e v) m r).re := by
    intro e he m r hr
    have h1 := exp_line (v := v) he m r
    refine ⟨fun hm => hr (by rw [← show Complex.exp (line (e v) m r) + v = pth e v r from h1]; exact hm), ?_⟩
    have h2 : ρ ≤ ‖Complex.exp (line (e v) m r)‖ := by
      by_contra h3
      refine hr (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, ← show Complex.exp (line (e v) m r) + v = pth e v r from h1,
        add_sub_cancel_right]
      exact not_le.1 h3
    rw [Complex.norm_exp] at h2
    exact lt_of_lt_of_le hre ((Real.log_le_iff_le_exp hρ).2 h2)
  have off : ∀ z (m : ℤ), z ∈ upSet (line (e₁ v) m) ∨ z ∈ downSet (line (e₁ v) m) → z ∉ range (line (e₁ v) m) := by
    intro z m hz
    obtain ⟨-, -, -, hcov, -⟩ := (properLine he₁ m).sides
    have : z ∈ upSet (line (e₁ v) m) ∪ downSet (line (e₁ v) m) := hz
    rwa [hcov] at this
  have key : ∀ m : ℤ, a₁ ∉ range (line (e₁ v) m) → a₁ ∉ range (line (e₂ v) (m - n₀)) ∧
      (a₁ ∈ upSet (line (e₁ v) m) ↔ a₁ ∈ upSet (line (e₂ v) (m - n₀))) := by
    intro m hm
    have hm₂ : a₁ ∉ range (line (e₂ v) (m - n₀)) := by
      rintro ⟨r, hr⟩
      rcases le_or_gt r t with hrt | hrt
      · have h1 := walls m (σ.symm ⟨r, hrt⟩)
        rw [σ.apply_symm_apply] at h1
        exact hm ⟨_, h1.symm.trans hr⟩
      · exact (far e₂ he₂ (m - n₀) r (o₂ r hrt.le)).1 (by rw [hr]; exact haV)
    exact ⟨hm₂, same_side (properLine he₁ m) (properLine he₂ (m - n₀)) σ (walls m) hVo
      (fun r hr => (far e₁ he₁ m r (o₁ r hr)).1) (fun r hr => (far e₂ he₂ (m - n₀) r (o₂ r hr)).1) hjoin
      (fun r hr => (far e₁ he₁ m r (o₁ r hr)).2) (fun r hr => (far e₂ he₂ (m - n₀) r (o₂ r hr)).2) hm hm₂⟩
  have hgap : a₁ ∈ Gap (e₂ v) (0 - n₀) := by
    have k0 := key 0 (off a₁ 0 (Or.inl ha₁.1))
    have k1 := key (0 + 1) (off a₁ (0 + 1) (Or.inr ha₁.2))
    refine ⟨k0.2.1 ha₁.1, ?_⟩
    rw [show (0 : ℤ) - n₀ + 1 = 0 + 1 - n₀ by ring]
    obtain ⟨-, -, hdis, hcov, -⟩ := (properLine he₂ (0 + 1 - n₀)).sides
    have h1 : a₁ ∈ upSet (line (e₂ v) (0 + 1 - n₀)) ∪ downSet (line (e₂ v) (0 + 1 - n₀)) := by
      rw [hcov]; exact k1.1
    rcases h1 with h1 | h1
    · obtain ⟨-, -, hdis₁, -⟩ := (properLine he₁ (0 + 1)).sides
      exact absurd ha₁.2 (disjoint_left.1 hdis₁ (k1.2.2 h1))
    · exact h1
  have hk : k₀ = n₀ := by
    have hp : a₁ + turn n₀ ∈ Gap (e₂ v) 0 := by
      have s1 := (shift_sides he₂ (0 - n₀) n₀ a₁).1
      have s2 := (shift_sides he₂ (0 - n₀ + 1) n₀ a₁).2
      rw [show (0 : ℤ) - n₀ + n₀ = 0 by ring] at s1
      rw [show (0 : ℤ) - n₀ + 1 + n₀ = 0 + 1 by ring] at s2
      exact ⟨s1.2 hgap.1, s2.2 hgap.2⟩
    have h2 : a₁ + turn n₀ + turn (k₀ - n₀) = a₂ := by
      rw [ha]; unfold turn; push_cast; ring
    have h3 : a₁ + turn n₀ + turn (k₀ - n₀) ∈ Strip (e₂ v) 0 := by
      rw [h2]
      exact ⟨subset_closure ha₂.1, subset_closure ha₂.2⟩
    have := gapOnce (e₂ v) v (W₂.hub hv) 0 _ _ hp h3
    omega
  rw [hk] at hidx
  exact Fin.ext (by omega)

end IGBlueprint.Lib.N34_4

end
