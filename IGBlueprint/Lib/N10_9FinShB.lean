import IGBlueprint.Lib.N10_9FinShA

/-!
# Node 10.9: the shields of a strip chain, returns, loops and the wall

`ty_ret`: returns; `ty_bad`: loops, closeness to the middle path and small disks at the wall, for a shield that is not flat and
a middle path that is far from the walls; `ty_flat`: the flat shield.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (Pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {p : Profile} {k : ℝ} {e : End} {s : Side}

theorem isOpen_hl (a b : ℝ) : IsOpen {p : Sph | high a p ∧ low b p} := (N14_1.isOpen_high _).inter (N14_1.isOpen_low _)

theorem isOpen_Rw (ℓ g η : ℝ) : IsOpen (Rw ℓ g η) := (isOpen_Rt _ _).inter (isOpen_OnP (isOpen_hl _ _))

theorem abs_lb' (b : Bool) (x y : ℝ) : |lb b x - lb b y| = |x - y| := by
  cases b
  · rfl
  · show |-x - -y| = _
    rw [neg_sub_neg, abs_sub_comm]

/-- **Returns of the shields.** -/
theorem ty_ret (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) (s : Side) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) : ∃ G L₁ : ℝ, 0 < G ∧ 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L → ∀ {g ℓ : ℝ}, G ≤ g → g + 1 / 2 < L →
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P →
      Sp P θ (fun (u : Site) X => Occ (sv p k s u.1 X).rep (Rt (hl e L D u.2 + ℓ) g)) := by
  obtain ⟨ε, hε, H⟩ := shield_row hk (hp.1 s) s e
  obtain ⟨θ₁, h1, h2, L₁, hL₁, H⟩ := H hθ hθ1 one_pos
  obtain ⟨G, hG, HC⟩ := ret_refl hk s (p.wall s) e ε h1
  refine ⟨G, L₁, hG, hL₁, fun L hL {g ℓ} hg hgL => ?_⟩
  have hg0 : 0 ≤ g := hG.le.trans hg
  have hl0 := abs_nonneg ℓ
  obtain ⟨D₀, hD₀, H⟩ := H L hL (W := |ℓ| + g + 1) (W' := |ℓ| + g + 2) (by positivity) (by positivity)
  refine ⟨D₀, hD₀, fun D hD P hP => ?_⟩
  have key := side_row hp hw hk hP s hθ.le (E := fun i => {x | Occ x.2.rep (Rw (hl e L D i + ℓ) g 1)})
    (fun i => measurable_snd (measurableSet_occ_rep (isOpen_Rw _ _ _))) fun M hM => ?_
  · refine key.mono hθ.le le_rfl (.of_forall fun X u h => ?_)
    exact occ_rw (ContinuousMap.continuous _) hg0 one_pos h
  refine H D hD M hM (O := fun i => Rw (hl e L D i + ℓ) g 1) (fun i => isOpen_Rw _ _ _)
    (fun j x hx => rw_near le_rfl (by rw [hl_sign]; linarith) x hx)
    (fun hz b Φ x y hxy d₀ hB T hT hTd => ?_) (fun hz j d₀ S' a1 a2 a3 a4 => ?_)
  · have h3 := HC hz b hxy hB.zp le_rfl (g := g) (by linarith) T (h := fun i => lb b (hl e L D i + ℓ)) (fun i hi => ?_)
      fun i hi j hj hij => ?_
    · have h4 : ∀ i, Op b (Rw (hl e L D i + ℓ) g 1) ⊆ Rt (lb b (hl e L D i + ℓ)) g := fun i => by
        have h4 : Rw (hl e L D i + ℓ) g 1 ⊆ Rt (hl e L D i + ℓ) g := fun x hx => hx.1
        cases b
        · exact h4
        · exact (Fx_mono h4).trans (Fx_Rt _ _).subset
      refine (measure_mono ?_).trans h3
      exact fun c hc i hi => occ_mono (h4 i) (hc i hi)
    · refine hB.cut (cb_middle b hM) ?_
      rw [show (eB b e).sign * lb b (hl e L D i + ℓ) = e.sign * (hl e L D i + ℓ) from eB_sign b e _]
      have h5 := sign_lv (e := e) (h := hl e L D i) (le_refl |ℓ|)
      rw [hl_sign] at h5
      linarith [hTd i hi]
    · have h5 := hT i hi j hj hij
      rw [Nat.cast_one, one_mul] at h5
      rw [abs_lb', add_sub_add_right_eq_sub, show |hl e L D i - hl e L D j| = _ from abs_lb false e _ _,
        add_sub_add_left_eq_sub]
      linarith
  · exact flat_no_rt a1 a2 a3 hg0 le_rfl (by rw [hl_sign]; linarith)

/-- **The flat shield is the wall.** -/
theorem ty_flat (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (e : End) (s : Side)
    (hz : e.displacement (p.wall s) = 0) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L → ∀ {A A' : ℝ}, 0 < A → A ≤ A' → ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ P, StripChain p k P → Sp P θ (fun (u : Site) X => Occ (sv p k s u.1 X).rep
        (sh (hl e L D u.2) (LpP A A' (fun n => 1 / ((n : ℝ) + 1)) ∪ OnP (Wd A \ closure s.physicalRay)))) := by
  obtain ⟨ε, hε, H⟩ := shield_row hk (hp.1 s) s e
  obtain ⟨θ₁, h1, h2, L₁, hL₁, H⟩ := H hθ hθ1 one_pos
  refine ⟨L₁, hL₁, fun L hL {A A'} hA hA' => ?_⟩
  obtain ⟨D₀, hD₀, H⟩ := H L hL (W := A') (W' := A' + 1) (by linarith) (by linarith)
  refine ⟨D₀, hD₀, fun D hD P hP => ?_⟩
  have ho : IsOpen (LpP A A' (fun n => 1 / ((n : ℝ) + 1)) ∪ OnP (Wd A \ closure s.physicalRay)) :=
    (isOpen_LpP _ _ _).union (isOpen_OnP ((isOpen_Wd _).sdiff isClosed_closure))
  refine side_row hp hw hk hP s hθ.le (E := fun i => {x | Occ x.2.rep (sh (hl e L D i) _)})
    (fun i => measurable_snd (measurableSet_occ_rep (isOpen_sh _ ho))) fun M hM => ?_
  have hn : ∀ j : ℕ, D + j * L - A' + A' ≤ e.sign * hl e L D j := fun j => by rw [hl_sign]; linarith
  refine H D hD M hM (fun i => isOpen_sh _ ho) (fun j x hx => ?_) (fun hz' => absurd hz hz')
    fun _ j d₀ S' a1 a2 a3 a4 => ?_
  · rcases hx with hx | hx
    · exact ⟨near_wd (hn j) (wd_mono hA' hx.1), near_wd (hn j) hx.2.2.1, near_wd (hn j) (wd_mono hA' hx.2.1)⟩
    · exact ⟨near_wd (hn j) (wd_mono hA' hx.1.1), near_wd (hn j) (wd_mono hA' hx.2.1.1),
        near_wd (hn j) (wd_mono hA' hx.2.2.1)⟩
  · intro h5
    rcases occ_union.1 h5 with h5 | h5
    · exact flat_no_lp a1 a2 a3 hA' (by rw [hl_sign]; linarith) (fun n => le_rfl) h5
    · exact flat_wall (A := A) a3 (by rw [hl_sign]; linarith) (fun q hq => hq) h5

/-! ### A middle path away from the walls -/

/-- The two walls. -/
def Ws : Set Sph := closure Side.left.physicalRay ∪ closure Side.right.physicalRay

theorem mem_Ws {q : Sph} (σ : Side) (h : q ∈ closure σ.physicalRay) : q ∈ Ws := by
  cases σ
  · exact Or.inl h
  · exact Or.inr h

/-- Closeness to the walls at the level `h`. -/
def FW (B δ h : ℝ) : Set Tr := sh h (OnP (NrP B δ Ws))

theorem apt_of {B δ : ℝ} (hδ : 0 < δ) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ {N : Curve} {h : ℝ} (σ : Side),
    ¬ Occ N.rep (FW (B + 1) δ h) → Apt (Kb σ N.trace) h B d := by
  obtain ⟨μ, hμ, H⟩ := log_dist B (half_pos hδ)
  refine ⟨min (μ / 2) 1, by positivity, min_le_right _ _, fun {N h} σ hn => ?_⟩
  have key : ∀ y ∈ Sclosed, ∀ y' ∈ Sclosed, logPoint y ∈ dl h '' closure σ.physicalRay → logPoint y' ∈ dl h '' N.trace →
      |y'.re| ≤ B → 2 * min (μ / 2) 1 ≤ ‖y' - y‖ := fun y hy y' hy' h1 h2 hB => by
    by_contra h3
    have h4 := H y' ⟨hy', hB⟩ y hy (by linarith [min_le_left (μ / 2) 1])
    obtain ⟨_, ⟨t, ht, rfl⟩, h5⟩ := h2
    refine hn (occ_onP (f := fun x => dl h (N.rep x)).2 ⟨⟨t, ht⟩, ?_⟩)
    show dl h (N.rep ⟨t, ht⟩) ∈ _
    rw [← N17_2Chart.run_coe N ⟨t, ht⟩, h5]
    rw [dl_rays] at h1
    exact ⟨Wd_log.2 (by linarith), _, mem_Ws σ h1, by linarith⟩
  intro s' y hy y' hy' h1 h2 hB hB'
  rcases side_cases σ s' with rfl | rfl
  · rw [Kb_self] at h1; rw [Kb_opp] at h2
    rw [norm_sub_rev]; exact key y hy y' hy' h1 h2 hB'
  · rw [Kb_opp] at h1; rw [opp_op, Kb_self] at h2
    exact key y' hy' y hy h2 h1 hB

theorem Op_FW (b : Bool) (B δ h : ℝ) : Op b (FW B δ h) = FW B δ (lb b h) := by
  cases b
  · rfl
  · show Fx (sh h _) = sh (-h) _
    rw [Fx_sh, Fx_OnP, exch_NrP]
    unfold Ws
    rw [image_union, ex_clos, ex_clos, union_comm]
    rfl

theorem isOpen_FW (B δ h : ℝ) : IsOpen (FW B δ h) := isOpen_sh _ (isOpen_OnP (isOpen_NrP _ _ _))

theorem meas_pb (A A' : ℝ) (ρ q : ℕ → ℝ) (δ h : ℝ) (s : Side) :
    MeasurableSet {x : Curve × Curve | Occ x.2.rep (PB A A' ρ q δ h s x.1)} := by
  have hc : Continuous (dl h) := dil_cont h
  have e1 : ∀ x : Curve × Curve, Occ x.2.rep (PB A A' ρ q δ h s x.1) ↔ (Occ x.2.rep (sh h (LpP A A' ρ)) ∨
      Mt x.2.rep x.1.rep {y | dl h y.1 ∈ Wd A ∧ dist (dl h y.1) (dl h y.2) < δ}) ∨
      Occ x.2.rep (sh h {y | ∃ s', ¬ s' = s.opp ∧ y ∈ OnP (DkP A s' q)}) := fun x => by
    refine occ_union.trans (or_congr (occ_union.trans (or_congr Iff.rfl ?_)) Iff.rfl)
    refine (occ_onP (f := fun t => dl h (x.2.rep t))).trans ⟨?_, ?_⟩
    · rintro ⟨t, h1, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, h2⟩
      exact ⟨t, ⟨z, hz⟩, h1, by rwa [N17_2Chart.run_coe x.1 ⟨z, hz⟩] at h2⟩
    · rintro ⟨t, z, h1, h2⟩
      exact ⟨t, h1, _, ⟨x.1.rep z, ⟨z, z.2, N17_2Chart.run_coe x.1 z⟩, rfl⟩, h2⟩
  simp only [e1]
  refine ((measurable_snd (measurableSet_occ_rep (isOpen_sh _ (isOpen_LpP _ _ _)))).union
    ((Ts.isOpen_mt (O := {y | dl h y.1 ∈ Wd A ∧ dist (dl h y.1) (dl h y.2) < δ}) ?_).measurableSet.preimage
      measurable_swap)).union (measurable_snd (measurableSet_occ_rep (isOpen_sh _ ?_)))
  · exact ((isOpen_Wd A).preimage (hc.comp continuous_fst)).inter (isOpen_lt ((hc.comp continuous_fst).dist
      (hc.comp continuous_snd)) continuous_const)
  · have e2 : {y : Tr | ∃ s', ¬ s' = s.opp ∧ y ∈ OnP (DkP A s' q)} = ⋃ s', ⋃ _ : ¬ s' = s.opp, OnP (DkP A s' q) := by
      ext y; simp
    rw [e2]
    exact isOpen_iUnion fun s' => isOpen_iUnion fun _ => isOpen_OnP (isOpen_DkP _ _ _)

end IGBlueprint.Lib.N10_9Fin
