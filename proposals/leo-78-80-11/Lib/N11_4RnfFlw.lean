import IGBlueprint.Lib.N11_4RnfSee

/-! # Node 11.4, `FlowStep`: the seen points keep side and order -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal
open QuantumZipper (fwdHull fwdMap fwdMapInv)
open QuantumZipper.RS (shiftDrive continuous_shiftDrive shiftDrive_zero)

namespace IGBlueprint.Lib.N11_4Rnf

open IGBlueprint IGBlueprint.Lib.N11_1Rep IGBlueprint.Lib.N11_4Rno

variable {a : Stage} {O : Set ℂ} {Y : ℂ → ℂ} {τ : ℝ≥0∞} {v c : ℝ≥0 → ℝ} {s s' : ℝ≥0} {x x' q q' : ℝ}

theorem mem_ball_real {t q ρ : ℝ} : (t : ℂ) ∈ ball (q : ℂ) ρ ↔ |t - q| < ρ := by
  rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; rfl

namespace Comp

variable (h : Comp a O Y τ v c)
include h

/-- The seen point at a later time is the image of the seen point; its place relative to the path is the same. -/
theorem keep (hss : s ≤ s') (hs' : (s' : ℝ≥0∞) < τ) (hv : View a O Y s x q) :
    View a O Y s' x (fwdMap (Dr a s) (s' - s) q).re ∧ N11_4Rnf.Near (Dr a s) (s' - s) q := by
  obtain ⟨ρ, Z, f, hS, -⟩ := h.seat ((ENNReal.coe_le_coe.2 hss).trans_lt hs') hv
  have h1 := h.later hS hv hss hs'
  rw [((hS.flow s' hss hs').2.2 q (mem_ball_self hS.sym.pos)).2] at h1
  exact ⟨h1, near_of hS hss hs'⟩

theorem keep_side (hss : s ≤ s') (hs' : (s' : ℝ≥0∞) < τ) (hv : View a O Y s x q) :
    ∃ q', View a O Y s' x q' ∧ (q < lo a s → q' < lo a s') ∧
    (lo a s < q → lo a s' < q') ∧ (q < 0 → q' < 0) ∧ (0 < q → 0 < q') ∧ (q < hi a s → q' < hi a s') ∧ (hi a s < q → hi a s' < q') := by
  obtain ⟨h1, h2⟩ := h.keep hss hs' hv
  have ht := sub_nn hss
  have e : (s : ℝ) + (s' - s) = s' := by ring
  have h3 := N4_1Gap.real_flow (continuous_shiftDrive h.cont s) (shiftDrive_zero a.toDrive.realDriver s) h2.self ⟨ht, le_rfl⟩
  refine ⟨_, h1, fun h4 => ?_, fun h4 => ?_, h3.2.2, h3.2.1, fun h4 => ?_, fun h4 => ?_⟩
  · have := lt_lo h.cont s.coe_nonneg ht h2 h4; rwa [e] at this
  · have := lo_lt h.cont s.coe_nonneg ht h2 h4; rwa [e] at this
  · have := lt_hi h.cont s.coe_nonneg ht h2 h4; rwa [e] at this
  · have := hi_lt h.cont s.coe_nonneg ht h2 h4; rwa [e] at this

/-- The ends of the image of the path go to the ends. -/
theorem keep_lo (hss : s ≤ s') (hs' : (s' : ℝ≥0∞) < τ) (hv : View a O Y s x (lo a s)) : View a O Y s' x (lo a s') := by
  obtain ⟨h1, h2⟩ := h.keep hss hs' hv
  have h3 := lo_eq h.cont s.coe_nonneg (sub_nn hss) h2.self
  rw [show (s : ℝ) + (s' - s) = s' by ring] at h3
  rw [show lo a s' = _ from h3.symm]; exact h1

theorem keep_hi (hss : s ≤ s') (hs' : (s' : ℝ≥0∞) < τ) (hv : View a O Y s x (hi a s)) : View a O Y s' x (hi a s') := by
  obtain ⟨h1, h2⟩ := h.keep hss hs' hv
  have h3 := hi_eq h.cont s.coe_nonneg (sub_nn hss) h2.self
  rw [show (s : ℝ) + (s' - s) = s' by ring] at h3
  rw [show hi a s' = _ from h3.symm]; exact h1

theorem near (hs : (s : ℝ≥0∞) < τ) (hv : View a O Y s x q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x', |x' - x| < δ → ∃ q', |q' - q| < ε ∧ View a O Y s x' q' := by
  obtain ⟨ρ, Z, f, hS, hZ⟩ := h.seat hs hv
  obtain ⟨δ, hδ, h1⟩ := hS.sym.inv (mem_ball_self hS.sym.pos) hε
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  obtain ⟨p, hp1, hp2, hp3, -, hp4⟩ := h1 x' (by rw [hZ, mem_ball_real]; exact hx')
  have e : p = (p.re : ℂ) := Complex.ext (by simp) (by simp [hp4 (Complex.ofReal_im _)])
  rw [e] at hp1 hp2 hp3
  have h2 := h.view hS hp1
  rw [hp3, Complex.ofReal_re] at h2
  exact ⟨p.re, mem_ball_real.1 hp2, h2⟩

theorem hit (hs : (s : ℝ≥0∞) < τ) (hv : View a O Y s x q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q', |q' - q| < δ → ∃ x', |x' - x| < ε ∧ View a O Y s x' q' := by
  obtain ⟨ρ, Z, f, hS, hZ⟩ := h.seat hs hv
  have hqm : (q : ℂ) ∈ ball (q : ℂ) ρ := mem_ball_self hS.sym.pos
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (hS.sym.diff.differentiableAt (isOpen_ball.mem_nhds hqm)).continuousAt ε hε
  refine ⟨min δ ρ, lt_min hδ hS.sym.pos, fun q' hq' => ?_⟩
  have hm := mem_ball_real.2 (hq'.trans_le (min_le_right _ _))
  refine ⟨(Z q').re, ?_, h.view hS hm⟩
  have h2 := h1 (mem_ball_real.2 (hq'.trans_le (min_le_left _ _)))
  rw [hZ, hS.sym.ofReal hm] at h2
  exact mem_ball_real.1 h2

/-- The normalised images of a seen point tend to the point. -/
theorem lim (hs : (s : ℝ≥0∞) < τ) (hv : View a O Y s x q) :
    Tendsto (fun s' : ℝ≥0 => ((fwdMap (Dr a s) (s' - s) q).re - v s') / c s') (tail τ) (𝓝 x) := by
  obtain ⟨ρ, Z, f, hS, hZ⟩ := h.seat hs hv
  have hqm : (q : ℂ) ∈ ball (q : ℂ) ρ := mem_ball_self hS.sym.pos
  have h1 := hS.lim q hqm
  rw [hZ] at h1
  refine ((Complex.continuous_re.tendsto _).comp h1).congr' ?_
  filter_upwards [tail_ge hs, tail_lt τ] with s' h2 h3
  show ((f s' q - (v s' : ℝ)) / (c s' : ℝ)).re = _
  rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, ((hS.flow s' h2 h3).2.2 q hqm).2]

theorem norm {p : ℝ≥0 → ℝ} (hp : ∀ᶠ s in tail τ, View a O Y s x (p s)) : Tendsto (fun s => (p s - v s) / c s) (tail τ) (𝓝 x) := by
  have := tail_neBot h.tpos
  obtain ⟨s, h1, hs⟩ := (hp.and (tail_lt τ)).exists
  refine (h.lim hs h1).congr' ?_
  filter_upwards [hp, tail_ge hs, tail_lt τ] with s' h2 h3 h4
  rw [(h.keep h3 h4 h1).1.uniq h2]

omit h in
theorem same (h1 : View a O Y s x q) (h2 : View a O Y s x' q) : x = x' := by
  have : (𝓝[H] (q : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot q
  exact_mod_cast tendsto_nhds_unique h1.forth h2.forth

theorem ord (hs : (s : ℝ≥0∞) < τ) (h1 : View a O Y s x q) (h2 : View a O Y s x' q') (hx : x < x') : q < q' := by
  have := tail_neBot h.tpos
  rcases lt_trichotomy q q' with h3 | h3 | h3
  · exact h3
  · subst h3; exact absurd (same h1 h2) hx.ne
  · refine absurd (le_of_tendsto_of_tendsto (h.lim hs h2) (h.lim hs h1) ?_) (not_le.2 hx)
    filter_upwards [tail_ge hs, tail_lt τ, h.pos] with s' h4 h5 h6
    have h7 := N4_1Gap.flow_mono (continuous_shiftDrive h.cont s) (shiftDrive_zero a.toDrive.realDriver s) (sub_nn h4) h3
      (h.keep h4 h5 h2).2.self (h.keep h4 h5 h1).2.self
    exact div_le_div_of_nonneg_right (by linarith) h6.le

/-- All but the last field of `Flow`. -/
theorem flow (hfin : ∃ E : Finset ℝ, ∀ x ∉ E, Good a O Y τ x) : Flow a O Y τ v c where
  keep _ _ _ _ h1 h2 h3 := h.keep_side h1 h2 h3
  near _ _ _ h1 h2 _ h3 := h.near h1 h2 h3
  hit _ _ _ h1 h2 _ h3 := h.hit h1 h2 h3
  ord _ _ _ _ _ h1 h2 h3 h4 := h.ord h1 h2 h3 h4
  norm _ _ h1 := h.norm h1
  fin := hfin

/-- An end of the image of the path is seen from one point of the chart at most. -/
theorem ends_lo : {x : ℝ | ∃ s : ℝ≥0, (s : ℝ≥0∞) < τ ∧ View a O Y s x (lo a s)}.Subsingleton := by
  rintro x ⟨s, h1, h2⟩ x' ⟨s', h3, h4⟩
  have hm : ((max s s' : ℝ≥0) : ℝ≥0∞) < τ := by rw [ENNReal.coe_max]; exact max_lt h1 h3
  exact same (h.keep_lo (le_max_left s s') hm h2) (h.keep_lo (le_max_right s s') hm h4)

theorem ends_hi : {x : ℝ | ∃ s : ℝ≥0, (s : ℝ≥0∞) < τ ∧ View a O Y s x (hi a s)}.Subsingleton := by
  rintro x ⟨s, h1, h2⟩ x' ⟨s', h3, h4⟩
  have hm : ((max s s' : ℝ≥0) : ℝ≥0∞) < τ := by rw [ENNReal.coe_max]; exact max_lt h1 h3
  exact same (h.keep_hi (le_max_left s s') hm h2) (h.keep_hi (le_max_right s s') hm h4)

theorem ne_zero (hs : (s : ℝ≥0∞) < τ) (hv : View a O Y s x q) : q ≠ 0 :=
  N4_1Gap.ne_zero_of_alive (shiftDrive_zero a.toDrive.realDriver s) (sub_nn le_rfl) (h.keep le_rfl hs hv).2.self

/-- **All but finitely many points are good**, as soon as all but one are seen. -/
theorem fin_of {P : Set ℝ} (hP : P.Subsingleton) (hs : ∀ x ∉ P, ∃ (s : ℝ≥0) (q : ℝ), 0 < s ∧ (s : ℝ≥0∞) < τ ∧ View a O Y s x q) :
    ∃ E : Finset ℝ, ∀ x ∉ E, Good a O Y τ x := by
  have hf := (hP.finite.union h.ends_lo.finite).union h.ends_hi.finite
  refine ⟨hf.toFinset, fun x hx => ?_⟩
  rw [Set.Finite.mem_toFinset, mem_union, mem_union, not_or, not_or] at hx
  obtain ⟨s, q, h1, h2, h3⟩ := hs x hx.1.1
  refine ⟨s, q, h1, h2, h3, ?_, h.ne_zero h2 h3, ?_⟩
  · rintro rfl; exact hx.1.2 ⟨s, h2, h3⟩
  · rintro rfl; exact hx.2 ⟨s, h2, h3⟩

end Comp

end IGBlueprint.Lib.N11_4Rnf
