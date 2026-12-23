import IGBlueprint.Lib.N72_6FinWlk
import IGBlueprint.Lib.N72_6FinHlrStr
import IGBlueprint.Lib.N66_1FinRArm

/-!
# Node 72.8, `RunUniq`: the walk has side charts

`Leg.sided`: at each time of a leg over the half-plane the walk has a side chart, for its normalised secants (as `N72_6Fin.Leg.bank`, with the side chart of the strand in place of its
heights). `sideWalk`, `side_full`: so one walk almost surely has side charts at all its times over the half-plane, off countably many.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Run

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier StageGood stand Banked Carries)
open IGBlueprint.Lib.N72_5Fin (SecantLift WalkTests Full)
open IGBlueprint.Lib.N66_1Fin (Sided cp)

variable {k : ℝ} {h : HField} {C S₀ : Set Sample} {R : Curve} {i : BoundaryTurn} {T T' : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {w : Word} {r₁ : ℝ} {ζ : ℝ → ℝ}
  {b : Steps} {u : BoundaryPlan} {E : Set (Word × (Stage × HField))}

/-- **A tested strand has side charts** at its times over the half-plane. -/
theorem strand_sided {g : HField} (hg : StageGood k S₀ w X g) (hT : N59_1Fin.Tested k C w X g) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hH : stand X r ∈ H) :
    Sided H (boundaryPassage k 0 X.path) r := by
  obtain ⟨τ, A, hrun⟩ := N62_8Fin.stage_clock hT.reg hT.life k
  have hrI : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
  have e : stand X r = X.η (τ r) := OnePoint.coe_injective ((N62_8Fin.stand_pt hg hrI).symm.trans (hrun r hrI))
  have hτ0 : 0 < τ r := by rw [← A.zero]; exact A.mono ⟨le_rfl, one_pos⟩ hrI hr.1
  have hc : Continuous fun s : ℝ => X.η s.toNNReal := hT.reg.cont.comp continuous_real_toNNReal
  have h1 : ∀ᶠ s in 𝓝 (τ r : ℝ), X.η s.toNNReal ∈ H := hc.continuousAt.eventually (N59_2Fin.isOpen_uh.mem_nhds (by show X.η (τ r : ℝ).toNNReal ∈ H; rw [Real.toNNReal_coe, ← e]; exact hH))
  obtain ⟨S, hS, hSl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (A.lt r hrI)
  have hS' : (τ r : ℝ) < S := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hS)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (Ioo_mem_nhds (NNReal.coe_pos.2 hτ0) hS'))
  rw [Real.ball_eq_Ioo] at h2
  obtain ⟨j, j1, j2⟩ := exists_rat_btwn (show (τ r : ℝ) - δ < τ r by linarith)
  obtain ⟨j', j3, j4⟩ := exists_between (show (τ r : ℝ) < τ r + δ by linarith)
  obtain ⟨-, m1, -⟩ := h2 j ⟨j1, by linarith⟩
  obtain ⟨-, m2, m3⟩ := h2 j' ⟨by linarith, j4⟩
  have hj : (j : ℝ).toNNReal < τ r := (Real.toNNReal_lt_iff_lt_coe m1.le).2 j2
  have hj' : τ r < j'.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 j3
  obtain ⟨n1, -, n3, -⟩ := hT.rat j (Real.toNNReal_pos.2 m1) ((ENNReal.coe_lt_coe.2 hj).trans (A.lt r hrI))
  refine Hlr.stage_sided hT.reg n1 n3 A (by simp [boundaryPassage]) (T := j'.toNNReal) ?_ (fun s h3 h4 => ?_) hr hj hj'
  · exact (ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe m2.le).2 m3)).trans hSl
  · have h5 : (j : ℝ) < s := (Real.toNNReal_lt_iff_lt_coe m1.le).1 h3
    have h6 : (s : ℝ) ≤ j' := (Real.le_toNNReal_iff_coe_le m2.le).1 h4
    have := (h2 s ⟨by linarith, by linarith⟩).1
    rwa [Real.toNNReal_coe] at this

/-- **The side charts on a leg** (COPY of `N72_6Fin.Leg.bank`, with `sided_carry`). -/
theorem leg_sided (L : N72_6Fin.Leg k C S₀ h R i T T' f θ X w r₁ ζ) (hR : R.Simple) (hst : R.start = pt 0) (hfin : pole ∉ (R.part 0 T).trace) {β : ℝ → ℝ → ℝ} (hβ : SecantLift R β)
    {t : ℝ} (ht : t ∈ Ioo T T') (hH : R.run t ∈ half) : Sided H (cp R β) t := by
  have hP := L.slit.plate
  have hg := L.good
  obtain ⟨ρ, c1, c2, c3, c4⟩ := L.inverse
  have hTT := L.lt
  have hT0 := L.zero_le
  have hT1 := L.le_one
  have t1 : t < 1 := ht.2.trans_le hT1
  have h01 : (0 : ℝ) ∈ Icc 0 r₁ := ⟨le_rfl, L.mem.1.le⟩
  have h11 : r₁ ∈ Icc 0 r₁ := ⟨L.mem.1.le, le_rfl⟩
  have htI : t ∈ Icc T T' := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨m1, m2⟩ := c3 t htI
  have r0 : 0 < ρ t := by rw [← c4 0 h01, L.zero]; exact c2 ⟨le_rfl, hTT.le⟩ htI ht.1
  have r1 : ρ t < r₁ := by rw [← c4 r₁ h11, L.one]; exact c2 htI ⟨hTT.le, le_rfl⟩ ht.2
  obtain ⟨r₂, a1, a2⟩ := exists_between r1
  have r21 : r₂ < 1 := a2.trans_le L.mem.2
  have hs2 : Icc 0 r₂ ⊆ Icc 0 r₁ := Icc_subset_Icc le_rfl a2.le
  have hs3 : Icc 0 r₂ ⊆ Ico (0 : ℝ) 1 := fun r hr => ⟨hr.1, hr.2.trans_lt r21⟩
  -- the lift
  obtain ⟨J, j1, j2, j3⟩ := N72_6Fin.joint hP
  obtain ⟨j4, j5⟩ := joint_pair j1 j2 j3
  -- the curve in the plane
  have fin : ∀ s ∈ Icc 0 T, R.run s = pt (crv R s) := fun s hs => by
    have h1 : R.run s ≠ pole := fun e => hfin (by
      rw [N47_3Fin.trace_part R le_rfl hT0 (hTT.le.trans hT1), ← e]; exact ⟨s, hs, rfl⟩)
    unfold crv
    induction hp : R.run s using OnePoint.rec with
    | infty => exact absurd hp h1
    | coe z => rfl
  have cc : ContinuousOn (crv R) (Icc 0 T) := fun s hs => by
    have h1 := (N17_2Window.continuous_run R).continuousAt (x := s)
    rw [ContinuousAt, fin s hs] at h1
    have h3 : ContinuousAt value (pt (crv R s)) := OnePoint.continuousAt_coe.2 continuousAt_id
    exact (h3.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have ln : ∀ r ∈ Icc 0 r₂, crv R (ζ r) = f (stand X r) := fun r hr => by
    unfold crv; rw [L.run r (hs2 hr) (hs3 hr).2]; rfl
  have sec := N62_8Fin.stand_secants hg
  have s0 := N62_8Fin.stand_zero hg
  have hz2 : 0 ≤ r₂ := (r0.trans a1).le
  have turn : ∀ {r r'}, 0 ≤ r → r < r' → r' ≤ r₂ → stand X r' ∈ H → β (ζ r) (ζ r') = (boundaryPassage k 0 X.path).arg r r' + J (stand X r) (stand X r') :=
    fun {r r'} h1 h2 h3 h4 => no_turn hP L.tame j1 j2 j3 hT0 cc (by show value (R.run 0) = 0; rw [show R.run 0 = pt 0 from hst]; rfl)
      (by have := ln 0 ⟨le_rfl, hz2⟩; rw [L.zero, s0] at this; exact this.symm)
      (fun s hs w hw e => L.slit.disj w hw (by
        show pt (f w) ∈ (R.part 0 T).trace
        rw [← e, ← fin s hs, N47_3Fin.trace_part R le_rfl hT0 (hTT.le.trans hT1)]; exact ⟨s, hs, rfl⟩))
      hβ.1 (hβ.2.1 hst) r21 ((N62_8Fin.stand_cont hg).mono hs3) s0 ((N62_8Fin.stand_inj hg).mono hs3) (fun r hr => N62_8Fin.stand_up hg (hs3 hr)) sec.1
      (fun r hr => by rw [sec.2 r hr, s0, sub_zero]) (L.cont.mono hs2) (L.mono.mono hs2) L.zero
      (fun r hr => ⟨by rw [← L.zero]; exact L.mono.monotoneOn h01 (hs2 hr) hr.1, by
        refine lt_of_lt_of_le ?_ hT1; rw [← L.one]; exact L.mono (hs2 hr) h11 (hr.2.trans_lt a2)⟩) ln h1 h2 h3 h4
  -- the side chart of the strand
  have hX0 : stand X (ρ t) ∈ H := L.up hR ⟨r0, r1.le⟩ (a1.trans r21) (by rw [m2]; exact hH)
  have b2 := strand_sided hg L.test ⟨r0, a1.trans r21⟩ hX0
  -- the times near `t`
  have hρc : ContinuousAt ρ t := c1.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hXc : ContinuousAt (stand X) (ρ t) := (N62_8Fin.stand_cont hg).continuousAt (Ico_mem_nhds r0 (a1.trans r21))
  have near : ∀ᶠ s in 𝓝 t, stand X (ρ s) ∈ H ∧ ρ s ∈ Ioo 0 r₂ ∧ s ∈ Ioo T T' :=
    ((hXc.comp hρc).eventually (N59_2Fin.isOpen_uh.mem_nhds hX0)).and ((hρc.eventually (Ioo_mem_nhds r0 a1)).and (Ioo_mem_nhds ht.1 ht.2))
  refine N66_1Fin.sided_carry (k := k) (V := H) (O := H) (c := 0) (f := f) (T := J) (β := θ) (I := {s | stand X (ρ s) ∈ H ∧ ρ s ∈ Ioo 0 r₂ ∧ s ∈ Ioo T T'})
    N59_2Fin.isOpen_uh hP.hol hP.inj hP.up j4 j5 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ near rfl b2
  · exact fun s hs => ⟨hT0.trans_lt hs.2.2.1, hs.2.2.2.trans_le hT1⟩
  · exact fun s hs => ⟨hs.2.1.1, hs.2.1.2.trans r21⟩
  · exact c2.mono fun s hs => Ioo_subset_Icc_self hs.2.2
  · exact c1.mono fun s hs => Ioo_subset_Icc_self hs.2.2
  · intro s hs
    refine ⟨hs.1, ?_⟩
    show f (stand X (ρ s)) = crv R s
    rw [← ln _ (Ioo_subset_Icc_self hs.2.1), (c3 s (Ioo_subset_Icc_self hs.2.2)).2]
  · intro s hs v hv hsv
    have e1 := turn hs.2.1.1.le (c2 (Ioo_subset_Icc_self hs.2.2) (Ioo_subset_Icc_self hv.2.2) hsv) hv.2.1.2.le hv.1
    rw [(c3 s (Ioo_subset_Icc_self hs.2.2)).2, (c3 v (Ioo_subset_Icc_self hv.2.2)).2] at e1
    show (0 : ℝ) + 0 + chi k * β s v = -(0 : ℝ) * chi k + chi k * ((boundaryPassage k 0 X.path).arg (ρ s) (ρ v) + J (stand X (ρ s)) (stand X (ρ v)))
    rw [e1]; ring

/-- The walks which have side charts at their times over the half-plane, off countably many. -/
def sideWalk (k : ℝ) : WalkTests := fun b u => {G |
  let R := (Outward.result k b u G).state.past
  R.Simple → ∀ β, SecantLift R β → ∃ E : Set ℝ, E.Countable ∧ ∀ v ∈ Ioo (0 : ℝ) 1, v ∉ E → R.run v ∈ half → Sided H (cp R β) v}

/-- **A good program has side charts.** -/
theorem side_of (hu : u.valid) (P : Prg k b u h C S₀ E) : h ∈ sideWalk k b u := by
  have hres := result_eq P.hk hu.2.2 P.path
  set N := bound b u with hN
  show (Outward.result k b u h).state.past.Simple → _
  generalize hRd : (Outward.result k b u h).state.past = R
  intro hR β hβ
  have hRN : (stg k b u h N).state.past = R := by rw [← hRd, hres]
  have hT := (P.path.st N).tame
  change Tame (stg k b u h N).state.past at hT
  rw [hRN] at hT
  refine cover P hR (G := fun v => R.run v ∈ half → Sided H (cp R β) v) (fun m T T' t0 tt t1 hd hm hm' => ?_) N 1 ⟨zero_le_one, le_rfl⟩ (by rw [hRN, N1_1.part_zero_one])
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨t0, tt.le.trans t1⟩
  have hTI' : T' ∈ Icc (0 : ℝ) 1 := ⟨t0.trans tt.le, t1⟩
  obtain ⟨hdone, i, -, hi⟩ := N42_1Fin.exists_turn hd
  by_cases hr : (stg k b u h m).state.runs k i.θ
  · rcases leg_of P.hk P.path (P.sam m) P.good P.test hR hd hi hr hTI'.1 hTI'.2 hm' with h4 | ⟨T₁, h4, h5, f, ϑ, X, w, r₁, ζ, L⟩
    · exact absurd (at_unique hR hTI hTI' (hm.symm.trans h4)) tt.ne
    obtain rfl := at_unique hR hTI ⟨h4.1, h4.2.le.trans t1⟩ (hm.symm.trans h5)
    exact ⟨∅, countable_empty, fun t ht _ hH => leg_sided L hR hT.start (by rw [← hm]; exact ((P.path.st m).live hdone).1.geo.fin) hβ ht hH⟩
  · rcases line_of P.hk P.path hR hd hi hr hTI'.1 hTI'.2 hm' with h4 | ⟨T₁, h4, h5, L⟩
    · exact absurd (at_unique hR hTI hTI' (hm.symm.trans h4)) tt.ne
    obtain rfl := at_unique hR hTI ⟨h4.1, h4.2.le.trans t1⟩ (hm.symm.trans h5)
    refine ⟨∅, countable_empty, fun t ht _ hH => ?_⟩
    obtain ⟨y, hy⟩ := L t ht
    rw [← hy] at hH; exact absurd hH (N7_3Fin.realPt_not_half y)

/-- **One walk almost surely has side charts.** -/
theorem side_full {K : ℝ} (hK : 4 < K) : Full (dual K) (sideWalk (dual K)) := by
  intro b u hb hu ha
  have hk := N47_2Fin.dual_flowing hK
  obtain ⟨S₀, hS₀, -⟩ := N62_8Fin.exists_read_carrier hk.1
  obtain ⟨E₁, hE₁, hf₁, hT⟩ := N59_1Fin.exists_tested hk hS₀
  obtain ⟨E₂, hE₂, hf₂, hG⟩ := N62_8Fin.stageStepD hk S₀ hS₀
  filter_upwards [ae_path hk hb hu ha, N59_1Fin.ae_launchE hk hb hu ha (hE₁.inter hE₂) fun w hw => (hf₁ w hw).and (hf₂ w hw)] with h h1 h2
  exact side_of hu ⟨hk, h1, h2, fun p hp => (hG p hp.2).toStageGoodC.toStageGood, fun p hp => hT p.1 p.2.1 p.2.2 hp.1⟩

end IGBlueprint.Lib.N72_8Fin.Run
