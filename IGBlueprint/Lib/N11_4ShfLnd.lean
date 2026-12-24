import IGBlueprint.Lib.N11_4ShfAft
import IGBlueprint.Lib.N11_4ShfNul
import IGBlueprint.Lib.N11_4SsaPos
import IGBlueprint.Lib.N11_4SsbOnc
import IGBlueprint.Lib.N11_4RflPath
import IGBlueprint.Lib.N11_4AcoJor
import IGBlueprint.Lib.N11_4SchPar

/-! # Node 11.4, `WholeStep`: a stroke which stops at the flank ends at a dead point of the word

`read_ded`: at a point of the flank off the path, which is no mark of the chord and lies in `ded`, the word is `≤ -2`: just beside it on both sides the reading is the
same, and one of the two sides comes after it. `stop_dead`: **the end of a stroke at the flank is a dead point of the word**, if the chord hits no mark at which the word
is `> -2` (`ae_polar`). -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N11_4Sdg (dead)
open IGBlueprint.Lib.N11_4Sdm (Pt Ready Stroke wal rdg ded wnd)
open IGBlueprint.Lib.N11_4Ssn (Posed)
open IGBlueprint.Lib.N11_4Sdj (Geo)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {z : Pt} {N₀ : ℕ} {B₀ Dm : ℝ}

/-- The word is constant beside a point which is no mark. -/
theorem cum_near {w : Word} (hw : w.ordered) {s : Side} {u : ℝ} (hu : u ∈ s.ray) (hm : u ∉ w.marks) :
    ∀ᶠ v in 𝓝 u, v ∈ s.ray ∧ v ∉ w.marks ∧ w.cum s |v| = w.cum s |u| := by
  have h1 : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have h2 : IsOpen (w.marks)ᶜ := (N4_5J.marks_fin w).isClosed.isOpen_compl
  have h3 : ∀ i : Fin (w.atSide s).length, ∀ᶠ v in 𝓝 u, (|((w.atSide s).get i).1| ≤ |v| ↔ |((w.atSide s).get i).1| ≤ |u|) := by
    intro i
    have hne : |((w.atSide s).get i).1| ≠ |u| := fun e => by
      have ho := hw
      refine hm ?_
      unfold Word.marks InteractingSLE.forceJumpSet
      cases s
      · refine Or.inr (Or.inl ⟨i, ?_⟩)
        have h5 : ((w.atSide .left).get i).1 ≤ 0 := ho.2.1 i
        have h6 := abs_ray hu
        rw [abs_of_nonpos h5, h6] at e
        have h7 : Side.left.sign = -1 := rfl
        rw [h7] at e
        show ((w.atSide .left).get i).1 = u
        linarith
      · refine Or.inr (Or.inr ⟨i, ?_⟩)
        have h5 : 0 ≤ ((w.atSide .right).get i).1 := ho.2.2.2 i
        have h6 := abs_ray hu
        rw [abs_of_nonneg h5, h6] at e
        have h7 : Side.right.sign = 1 := rfl
        rw [h7] at e
        show ((w.atSide .right).get i).1 = u
        linarith
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with v hv
      exact ⟨fun _ => h.le, fun _ => hv.le⟩
    · filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with v hv
      exact ⟨fun k => absurd hv (not_lt.2 k), fun k => absurd h (not_lt.2 k)⟩
  filter_upwards [h1.mem_nhds hu, h2.mem_nhds hm, eventually_all.2 h3] with v a1 a2 a3
  refine ⟨a1, a2, ?_⟩
  unfold Word.cum
  exact Finset.sum_congr rfl fun i _ => if_congr (a3 i) rfl rfl

/-- A point of the closed half line beside the two ends. -/
theorem ray_val {s : Side} {q : Sph} (h : q ∈ closure s.physicalRay) (h0 : q ≠ pt 0) (h1 : q ≠ pole) :
    0 < ‖value q‖ ∧ q = realPt (s.sign * ‖value q‖) := by
  obtain ⟨x, hx, rfl⟩ := N11_4Aco.ray_re h h0 h1
  have e : ‖value (realPt x)‖ = |x| := by
    show ‖((x : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [e, abs_ray hx, ss]
  exact ⟨hx, rfl⟩

/-- **The reading at a point of `ded`** which is no mark. -/
theorem read_ded (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (P : Posed Φ univ z) {s : Side} {u : ℝ} (hu : u ∈ s.ray) (hm : u ∉ z.d.w.marks)
    (hw : z.d.f (realPt u) ∈ wal Φ z.y) (hP : z.d.f (realPt u) ∉ z.P.trace) (hx : z.d.f (realPt u) ∉ z.x.trace)
    (h0 : z.d.f (realPt u) ≠ pt 0) (h1 : z.d.f (realPt u) ≠ pole) (hd : z.d.f (realPt u) ∈ ded Φ z.y) : z.d.w.cum s |u| ≤ -2 := by
  have hc : Continuous fun v : ℝ => z.d.f (realPt v) :=
    P.chart.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun v => realPt_mem v
  have off : ∀ {C : Set Sph}, IsClosed C → z.d.f (realPt u) ∉ C → ∀ᶠ v in 𝓝 u, z.d.f (realPt v) ∉ C := fun hC hn =>
    hc.continuousAt.eventually (hC.isOpen_compl.mem_nhds hn)
  have hflank : ∀ {v : ℝ}, v ∈ s.ray → v ∉ z.d.w.marks → z.d.f (realPt v) ∈ wal Φ z.y → z.d.f (realPt v) ∉ z.P.trace →
      z.d.w.cum s |v| = rdg Φ (z.d.f (realPt v)) := fun a b c d => P.readings.flank s _ a b (mem_univ _) c d
  -- beside the point: on the flank, off the path, with the same reading
  have near : ∀ᶠ v in 𝓝 u, z.d.f (realPt v) ∈ wal Φ z.y ∧ z.d.f (realPt v) ∉ z.P.trace ∧ z.d.f (realPt v) ≠ pt 0 ∧ z.d.f (realPt v) ≠ pole ∧
      rdg Φ (z.d.f (realPt v)) = z.d.w.cum s |u| := by
    filter_upwards [cum_near P.ordered hu hm, off (N11_4Ssn.once_tr_closed _) hP, off (N11_4Ssn.once_tr_closed _) hx, off (isClosed_singleton (x := pt 0)) h0,
      off (isClosed_singleton (x := pole)) h1] with v a1 a2 a3 a4 a5
    have h2 : z.d.f (realPt v) ∈ wal Φ z.y := by
      rcases P.bank_cut s ⟨_, ⟨v, a1.1, rfl⟩, rfl⟩ with (k | k) | k
      · exact k
      · exact absurd k a3
      · exact absurd k a2
    exact ⟨h2, a2, a4, a5, by rw [← a1.2.2]; exact (hflank a1.1 a1.2.1 h2 a2).symm⟩
  by_cases hiΦ : Φ.i = true
  · have h2 : rdg Φ (z.d.f (realPt u)) ≤ -2 := by have h3 := hd; simp only [ded, hiΦ, ite_true, mem_ofPred_eq] at h3; exact h3
    rw [hflank hu hm hw hP]; exact h2
  by_contra hlt
  rw [not_le] at hlt
  have hd' : z.d.f (realPt u) ∈ closure Φ.s.physicalRay → ∀ᶠ r : ℝ in 𝓝[<] ‖value (z.d.f (realPt u))‖, realPt (Φ.s.sign * r) ∈ wal Φ z.y →
      rdg Φ (realPt (Φ.s.sign * r)) ≤ -2 := by
    have h3 := hd; simp only [ded, hiΦ, mem_ofPred_eq] at h3; exact h3
  -- the flank beside the point lies on the half line
  have onr : ∀ {v : ℝ}, rdg Φ (z.d.f (realPt v)) = z.d.w.cum s |u| → z.d.f (realPt v) ∈ closure Φ.s.physicalRay := fun {v} e => by
    by_contra hn
    have h3 : rdg Φ (z.d.f (realPt v)) = -2 := by unfold rdg; simp only [hiΦ, hn, ite_false]; simp
    rw [h3] at e; exact hlt.ne e
  set ρ : ℝ → ℝ := fun v => ‖value (z.d.f (realPt v))‖ with hρ
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 near
  have hJ : ∀ v ∈ Ioo (u - ε) (u + ε), _ := fun v hv => hb (y := v) (by rw [Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have huJ : u ∈ Ioo (u - ε) (u + ε) := ⟨by linarith, by linarith⟩
  have hval : ∀ v ∈ Ioo (u - ε) (u + ε), z.d.f (realPt v) = realPt (Φ.s.sign * ρ v) := fun v hv => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hJ v hv
    exact (ray_val (onr a5) a3 a4).2
  have cρ : ContinuousOn ρ (Ioo (u - ε) (u + ε)) := fun v hv => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hJ v hv
    have h2 : ContinuousAt (fun q : Sph => ‖value q‖) (z.d.f (realPt v)) := (N4_5.continuousAt_value a4).norm
    exact (ContinuousAt.comp (f := fun v : ℝ => z.d.f (realPt v)) h2 hc.continuousAt).continuousWithinAt
  have iρ : InjOn ρ (Ioo (u - ε) (u + ε)) := fun v hv v' hv' e => by
    obtain ⟨a1, a2, -⟩ := hJ v' hv'
    have e1 : z.d.f (realPt v) = z.d.f (realPt v') := by rw [hval v hv, hval v' hv']; exact congrArg (fun r => realPt (Φ.s.sign * r)) e
    exact Complex.ofReal_injective (OnePoint.coe_injective (P.once a1 a2 (realPt_mem v) (realPt_mem v') e1 rfl))
  -- points with a smaller value come arbitrarily close
  have h6 := hd' (onr (hJ u huJ).2.2.2.2)
  have small : ∃ᶠ v in 𝓝[≠] u, ρ v < ρ u := by
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith : u - ε < u + ε) cρ iρ with hmo | hmo
    · refine Frequently.filter_mono (f := 𝓝[<] u) ?_ (nhdsWithin_mono u fun v (hv : v < u) => hv.ne)
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds huJ.1 huJ.2)] with v hv hv'
      exact hmo hv' huJ hv
    · refine Frequently.filter_mono (f := 𝓝[>] u) ?_ (nhdsWithin_mono u fun v (hv : u < v) => hv.ne')
      refine Eventually.frequently ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds huJ.1 huJ.2)] with v hv hv'
      exact hmo huJ hv' hv
  obtain ⟨δ, hδ, h7⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h6
  have h8 : ∀ᶠ v in 𝓝[≠] u, δ < ρ v ∧ v ∈ Ioo (u - ε) (u + ε) := by
    refine nhdsWithin_le_nhds ?_
    have h9 : ContinuousAt ρ u := cρ.continuousAt (Ioo_mem_nhds huJ.1 huJ.2)
    filter_upwards [h9.eventually (lt_mem_nhds (show δ < ρ u from hδ)), Ioo_mem_nhds huJ.1 huJ.2] with v a b
    exact ⟨a, b⟩
  obtain ⟨v, hv, hv1, hv2⟩ := (small.and_eventually h8).exists
  obtain ⟨a1, -, -, -, a5⟩ := hJ v hv2
  have h9 : rdg Φ (realPt (Φ.s.sign * ρ v)) ≤ -2 := h7 ⟨hv1, hv⟩ (by rw [← hval v hv2]; exact a1)
  rw [← hval v hv2, a5] at h9
  exact absurd h9 (not_le.2 hlt)

/-- **The end of a stroke at the flank is a dead point of the word.** `p` is the point of the chord in the half plane. -/
theorem stop_dead (T : N11_4Sch.Site Φ Dm) (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {σ : Curve} (S : Stroke Φ z σ) (hV : σ.finish ∉ Φ.V Φ.b)
    {p : Sph} (hp : p ∈ closure half) (ep : z.d.f p = σ.finish)
    (hpol : ∀ s : Side, ∀ x ∈ z.d.w.marks, 0 < s.sign * x → -2 < z.d.w.cum s (s.sign * x) → realPt x ≠ p) : ∃ s, p ∈ dead s z.d.w := by
  have P : Posed Φ univ z := by
    have h1 := N11_4Ssa.posed T.geo T.base₀ h
    rwa [show N11_4Ssn.zone Φ z = univ from ite_eq_right hi] at h1
  obtain ⟨k1, k2, k3, -⟩ := S.stop.resolve_left fun k => hV k.2.1
  rw [← ep] at k1 k2 k3
  have ends : ∀ e : End, z.d.f p ≠ e.turn (pt 0) := fun e he => by
    have hab : e = Φ.a ∨ e = Φ.b := by
      have : Φ.a ≠ Φ.b := by unfold Strand.a Strand.b endA endB; cases Φ.i <;> simp
      cases e <;> cases ha : Φ.a <;> cases hb : Φ.b <;> simp_all
    rcases hab with rfl | rfl
    · exact k3 (he ▸ Or.inl (N11_4Rfl.end_near _ _))
    · exact k3 (he ▸ Or.inr (N11_4Rfl.end_near _ _))
  have e0 : z.d.f p ≠ pt 0 := ends .bottom
  have e1 : z.d.f p ≠ pole := by
    have h2 := ends .top
    rcases N11_4Ssn.end_two .top with h3 | h3
    · exact absurd h3 (by rw [show End.top.turn (pt 0) = pole from N15_7.stripChart_exchange.1.2.1]; exact fun h4 => OnePoint.coe_ne_infty _ h4.symm)
    · rwa [h3] at h2
  have hst : σ.finish ≠ σ.start := fun e => one_ne_zero (S.simple i1 i0 e)
  have hP : z.d.f p ∉ z.P.trace := fun hh => hst (S.meet ⟨⟨1, i1, rfl⟩, ep ▸ hh⟩)
  have hx : z.d.f p ∉ z.x.trace := by
    rintro ⟨r, hr, e⟩
    obtain ⟨φ, V, L, -, -⟩ := P.lane
    rcases hr.1.eq_or_lt with r0 | r0
    · subst r0; exact e0 (e.symm.trans L.mid.1.1)
    · rcases hr.2.eq_or_lt with r1 | r1
      · subst r1; exact e1 (e.symm.trans L.mid.1.2.1)
      · exact disjoint_left.1 P.apart k1 ⟨r, ⟨r0, r1⟩, e⟩
  rcases closed_cases hp with hh | hh | ⟨u, rfl⟩
  · obtain ⟨c, -, hc⟩ := h.region
    have h2 : z.d.f p ∈ z.d.region := mem_image_of_mem _ hh
    rw [hc] at h2
    exact absurd (Or.inl (by rw [N11_4Ssn.flks]; exact Or.inl k1)) (connectedComponentIn_subset _ _ h2).2
  · subst hh; exact absurd h.goal (ends _)
  have u0 : u ≠ 0 := by
    rintro rfl
    refine hst (ep.symm.trans (Eq.trans ?_ S.start.symm))
    rw [realPt_zero]; rfl
  obtain ⟨s, hs⟩ : ∃ s : Side, u ∈ s.ray := by
    rcases lt_or_gt_of_ne u0 with h2 | h2
    · exact ⟨.left, by show 0 < Side.left.sign * u; simp [Side.sign, h2]⟩
    · exact ⟨.right, by show 0 < Side.right.sign * u; simp [Side.sign, h2]⟩
  refine ⟨s, dead_iff hs ?_⟩
  by_cases hm : u ∈ z.d.w.marks
  · by_contra hn
    rw [not_le, abs_ray hs] at hn
    exact hpol s u hm hs hn rfl
  · exact read_ded h hi P hs hm k1 hP hx e0 e1 k2

end IGBlueprint.Lib.N11_4Shf
