import IGBlueprint.Lib.N11_4SqfWrd
import IGBlueprint.Lib.N4_6ReceivingPiece

/-! # Node 11.4, the middle of a walk, `RecStep`: the way out of a shut gate

`cum_const`: the reading is constant between marks. `escape`: from an access in a shut gate one comes off the gates without passing a mark: the only mark in a gate is its
tip, which has one access. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw

theorem site_mark {w : Word} {s : Side} {a : ℝ × ℝ} (h : a ∈ w.atSide s) : a.1 ∈ w.marks := N4_6ReceivingPiece.site_mem_marks ⟨a.2, h⟩

theorem cum_const {w : Word} (hw : w.ordered) (s : Side) {r r' : ℝ} (h : ∀ m ∈ w.marks, (s.sign * m ≤ r ↔ s.sign * m ≤ r')) : w.cum s r = w.cum s r' := by
  rw [N7_3Fin.cum_eq hw, N7_3Fin.cum_eq hw]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  simp only [h a.1 (site_mark ha)]

theorem abs_ray {s : Side} {v : ℝ} (hv : v ∈ s.ray) : |v| = s.sign * v := by
  have h : 0 < s.sign * v := hv
  rw [← abs_of_pos h, abs_mul]; cases s <;> simp [Side.sign]

theorem sg_ray {s : Side} {ρ : ℝ} (h : 0 < ρ) : s.sign * ρ ∈ s.ray := by show 0 < s.sign * (s.sign * ρ); rwa [sgq]

/-- Near an access which is not a mark there is no mark. -/
theorem near_const {M : Set ℝ} (hM : M.Finite) {s : Side} {v : ℝ} (hv : v ∈ s.ray) (hn : v ∉ M) :
    ∀ᶠ w in 𝓝 v, w ∈ s.ray ∧ w ∉ M ∧ ∀ m ∈ M, (s.sign * m ≤ |v| ↔ s.sign * m ≤ |w|) := by
  have h1 : ∀ᶠ w in 𝓝 v, w ∈ s.ray := by
    have : ContinuousAt (fun w : ℝ => s.sign * w) v := by fun_prop
    exact this.eventually (lt_mem_nhds hv)
  have h2 : ∀ᶠ w in 𝓝 v, w ∉ M := hM.isClosed.isOpen_compl.mem_nhds hn
  have h3 : ∀ m ∈ M, ∀ᶠ w in 𝓝 v, (s.sign * m ≤ s.sign * v ↔ s.sign * m ≤ s.sign * w) := fun m hm => by
    have hc : ContinuousAt (fun w : ℝ => s.sign * w) v := by fun_prop
    rcases lt_trichotomy (s.sign * m) (s.sign * v) with k | k | k
    · filter_upwards [hc.eventually (lt_mem_nhds k)] with w hw
      exact ⟨fun _ => le_of_lt hw, fun _ => k.le⟩
    · exact absurd (by rw [← sgq s m, k, sgq] : m = v) fun e => hn (e ▸ hm)
    · filter_upwards [hc.eventually (gt_mem_nhds k)] with w hw
      exact ⟨fun h => absurd h (not_le.2 k), fun h => absurd h (not_le.2 hw)⟩
  filter_upwards [h1, h2, (Filter.eventually_all_finite hM).2 h3] with w a b c
  refine ⟨a, b, fun m hm => ?_⟩
  rw [abs_ray hv, abs_ray a]; exact c m hm

theorem realPt_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem pole_ray (s : Side) (m : ℝ) : pole ∈ closure ((fun ρ => realPt (s.sign * ρ)) '' Ioi m) := by
  have h1 : Tendsto (fun ρ : ℝ => realPt (s.sign * ρ)) atTop (𝓝 pole) := by
    have h2 : Tendsto (fun ρ : ℝ => ((s.sign * ρ : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun ρ => ?_) tendsto_id
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]
      exact le_abs_self ρ
    have h3 : Tendsto ((↑) : ℂ → Sph) (Filter.coclosedCompact ℂ) (𝓝 pole) := OnePoint.tendsto_coe_infty
    rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h3
    exact h3.comp h2
  exact mem_closure_of_tendsto h1 ((eventually_gt_atTop m).mono fun ρ hρ => ⟨ρ, hρ, rfl⟩)

/-- **The way out.** -/
theorem escape {f : Sph → Sph} (hf : ContinuousOn f (closure half)) {ι : Type} [Finite ι] {C : ι → Set Sph} {tip : ι → Sph} (hC : ∀ i, IsClosed (C i))
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (mt : ∀ i, tip i ∈ C i) {M : Set ℝ} (hM : M.Finite) (h0 : ∀ i, f (pt 0) ∉ C i)
    (tm : ∀ m ∈ M, m ≠ 0 → ∀ i, f (realPt m) ∈ C i → ∃ j, f (realPt m) = tip j) (tp : ∃ j, f pole = tip j)
    (tu : ∀ i, ∀ u ∈ closure half, ∀ v ∈ closure half, f u = tip i → f v = tip i → u = v) {s : Side} {v : ℝ} (hv : v ∈ s.ray) (hn : v ∉ M) :
    ∃ w ∈ s.ray, w ∉ M ∧ (∀ i, f (realPt w) ∉ C i) ∧ ∀ m ∈ M, (s.sign * m ≤ |v| ↔ s.sign * m ≤ |w|) := by
  set ψ : ℝ → Sph := fun ρ => realPt (s.sign * ρ) with hψ
  have ψc : Continuous ψ := realPt_cont.comp (continuous_const.mul continuous_id)
  have ψm : ∀ ρ, ψ ρ ∈ closure half := fun ρ => N9_8.realPt_mem_closure_half _
  have r0 : 0 < s.sign * v := hv
  set ρ₀ := s.sign * v with hρ₀
  rw [abs_ray hv]
  -- the marks on this side
  let Q : Set ℝ := insert 0 ((fun m => s.sign * m) '' M)
  have Qf : Q.Finite := (hM.image _).insert _
  have Qn : ρ₀ ∉ Q := by
    rintro (k | ⟨m, hm, k⟩)
    · exact r0.ne' k
    · exact hn ((show m = v from (sgq s m).symm.trans ((congrArg (fun q => s.sign * q) k).trans (sgq s v))) ▸ hm)
  obtain ⟨m0, ⟨hm0, lt0⟩, max0⟩ := (Qf.inter_of_left {ρ | ρ < ρ₀}).exists_maximalFor id _ ⟨0, .inl rfl, r0⟩
  have max0' : ∀ m ∈ Q, m < ρ₀ → m ≤ m0 := fun m h1 h2 => (le_total m m0).elim id fun k => max0 ⟨h1, h2⟩ k
  have pos0 : 0 ≤ m0 := max0' 0 (.inl rfl) r0
  let I : Set ℝ := {ρ | m0 < ρ ∧ ∀ m ∈ Q, ρ₀ < m → ρ < m}
  have mI : ρ₀ ∈ I := ⟨lt0, fun _ _ h => h⟩
  have cI : IsPreconnected I := by
    refine Set.OrdConnected.isPreconnected ⟨fun a ha b hb x hx => ⟨ha.1.trans_le hx.1, fun m hm k => hx.2.trans_lt (hb.2 m hm k)⟩⟩
  by_contra hno
  have inG : ∀ ρ ∈ I, ∃ i, f (ψ ρ) ∈ C i := fun ρ hρ => by
    by_contra k
    push Not at k
    have hp : 0 < ρ := pos0.trans_lt hρ.1
    have hr := sg_ray (s := s) hp
    have cmp : ∀ m ∈ M, (s.sign * m ≤ ρ₀ ↔ s.sign * m ≤ ρ) := fun m hm => by
      have hq : s.sign * m ∈ Q := .inr ⟨m, hm, rfl⟩
      constructor
      · intro h
        exact (max0' _ hq (lt_of_le_of_ne h fun e => Qn (e ▸ hq))).trans hρ.1.le
      · intro h
        by_contra h'
        exact absurd (hρ.2 _ hq (not_le.1 h')) (not_lt.2 h)
    refine hno ⟨s.sign * ρ, hr, fun hm => ?_, k, fun m hm => by rw [abs_ray hr, sgq]; exact cmp m hm⟩
    have hq : ρ ∈ Q := .inr ⟨_, hm, sgq s ρ⟩
    rcases lt_trichotomy ρ ρ₀ with h | h | h
    · exact absurd (max0' _ hq h) (not_le.2 hρ.1)
    · exact Qn (h ▸ hq)
    · exact lt_irrefl _ (hρ.2 _ hq h)
  obtain ⟨j, hj⟩ := inG ρ₀ mI
  have one : f '' (ψ '' I) ⊆ C j := by
    have h1 : IsPreconnected (f '' (ψ '' I)) := (cI.image _ ψc.continuousOn).image _ (hf.mono (by rintro _ ⟨ρ, -, rfl⟩; exact ψm ρ))
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 h1 (C j) (⋃ i : {i // i ≠ j}, C i) (hC j) (isClosed_iUnion_of_finite fun i => hC i) ?_ ?_).resolve_right ?_
    · rintro _ ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := inG ρ hρ
      by_cases e : i = j
      · exact .inl (e ▸ hi)
      · exact .inr (mem_iUnion.2 ⟨⟨i, e⟩, hi⟩)
    · refine eq_empty_of_forall_notMem ?_
      rintro q ⟨-, h1, h2⟩
      obtain ⟨⟨i, hi⟩, h3⟩ := mem_iUnion.1 h2
      exact disjoint_left.1 (dis i j hi) h3 h1
    · intro h
      obtain ⟨⟨i, hi⟩, h3⟩ := mem_iUnion.1 (h ⟨_, ⟨ρ₀, mI, rfl⟩, rfl⟩)
      exact disjoint_left.1 (dis i j hi) h3 hj
  have cl : ∀ q ∈ closure half, q ∈ closure (ψ '' I) → f q ∈ C j := fun q hq h =>
    closure_minimal one (hC j) (((hf q hq).mono (by rintro _ ⟨ρ, -, rfl⟩; exact ψm ρ)).mem_closure_image h)
  have tj : ∀ i, tip i ∈ C j → i = j := fun i h => by_contra fun e => disjoint_left.1 (dis i j e) (mt i) h
  -- the lower end
  have low : ψ m0 ∈ closure (ψ '' I) := by
    refine image_closure_subset_closure_image ψc ⟨m0, ?_, rfl⟩
    refine closure_mono (fun ρ hρ => ⟨hρ.1, fun m hm k => (hρ.2.trans k : ρ < m)⟩ : Ioo m0 ρ₀ ⊆ I) ?_
    rw [closure_Ioo lt0.ne]; exact ⟨le_rfl, lt0.le⟩
  have e0 : f (ψ m0) = tip j := by
    have h := cl _ (ψm _) low
    rcases hm0 with k | ⟨m, hm, k⟩
    · refine absurd h ?_
      have : ψ m0 = pt 0 := by rw [k]; show realPt (s.sign * 0) = _; rw [mul_zero, N7_3Fin.realPt_zero]
      rw [this]; exact h0 j
    · have e : ψ m0 = realPt m := by rw [← k]; show realPt (s.sign * (s.sign * m)) = _; rw [sgq]
      by_cases hz : m = 0
      · refine absurd h ?_
        rw [e, hz, N7_3Fin.realPt_zero]; exact h0 j
      · rw [e] at h ⊢
        obtain ⟨i, hi⟩ := tm m hm hz j h
        rw [hi, tj i (hi ▸ h)]
  -- the upper end
  by_cases hu : ∃ m ∈ Q, ρ₀ < m
  · obtain ⟨m', hm', hl'⟩ := hu
    obtain ⟨m1, ⟨hm1, lt1⟩, min1⟩ := (Qf.inter_of_left {ρ | ρ₀ < ρ}).exists_minimalFor id _ ⟨m', hm', hl'⟩
    have min1' : ∀ m ∈ Q, ρ₀ < m → m1 ≤ m := fun m h1 h2 => (le_total m1 m).elim id fun k => min1 ⟨h1, h2⟩ k
    have up : ψ m1 ∈ closure (ψ '' I) := by
      refine image_closure_subset_closure_image ψc ⟨m1, ?_, rfl⟩
      refine closure_mono (fun ρ hρ => ⟨lt0.trans hρ.1, fun m hm k => hρ.2.trans_le (min1' m hm k)⟩ : Ioo ρ₀ m1 ⊆ I) ?_
      rw [closure_Ioo (ne_of_lt lt1)]; exact ⟨le_of_lt lt1, le_rfl⟩
    have h := cl _ (ψm _) up
    have p1 : 0 < m1 := r0.trans lt1
    have e1 : f (ψ m1) = tip j := by
      rcases hm1 with k | ⟨m, hm, k⟩
      · exact absurd k p1.ne'
      · have e : ψ m1 = realPt m := by rw [← k]; show realPt (s.sign * (s.sign * m)) = _; rw [sgq]
        have hz : m ≠ 0 := by rintro rfl; rw [← k] at p1; simp at p1
        rw [e] at h ⊢
        obtain ⟨i, hi⟩ := tm m hm hz j h
        rw [hi, tj i (hi ▸ h)]
    have := N7_3Fin.realPt_inj (tu j _ (ψm _) _ (ψm _) e0 e1)
    have h2 := congrArg (fun q => s.sign * q) this
    simp only [sgq] at h2
    exact absurd (lt0.trans lt1) (not_lt.2 h2.ge)
  · push Not at hu
    have hp : pole ∈ closure (ψ '' I) := by
      have hs : Ioi m0 ⊆ I := fun ρ hρ => ⟨hρ, fun m hm k => absurd k (not_lt.2 (hu m hm))⟩
      exact closure_mono (image_mono hs) (pole_ray s m0)
    have h := cl _ N4_5.pole_mem_closure_half hp
    obtain ⟨i, hi⟩ := tp
    have e1 : f pole = tip j := by rw [hi, tj i (hi ▸ h)]
    exact absurd (tu j _ (ψm _) _ N4_5.pole_mem_closure_half e0 e1) (OnePoint.coe_ne_infty _)

end IGBlueprint.Lib.N11_4Sqf
