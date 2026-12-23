import IGBlueprint.Lib.N72_6FinWlkLeg
import IGBlueprint.Lib.N72_6FinWlkCal
import IGBlueprint.Lib.N72_6FinReaDefs
import IGBlueprint.Lib.N62_8FinBkMove
import IGBlueprint.Lib.N53_1FinGenShf
import IGBlueprint.Lib.N53_1FinGenCap
import IGBlueprint.Lib.N66_1FinRStrB

/-!
# Node 72.6, `WalkStep`: the heights on one leg

`Leg.bank`: at each time of a leg over the half-plane the walk has the flow line heights of the angle of the leg, for its normalised secants, without extra turns.
`Leg.value`: off countably many times of a leg the field has one value in each half disc along the walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier StageGood stand Banked Carries)
open IGBlueprint.Lib.N72_5Fin (SecantLift)
open QuantumZipper (Hbar)

variable {k : ℝ} {h : HField} {C S₀ : Set Sample} {R : Curve} {i : BoundaryTurn} {T T' : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {X : Stage} {w : Word} {r₁ : ℝ} {ζ : ℝ → ℝ}

namespace Leg

variable (L : Leg k C S₀ h R i T T' f θ X w r₁ ζ)
include L

theorem img : ζ '' Icc 0 r₁ = Icc T T' := by
  have h0 := L.mem.1.le
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨by rw [← L.zero]; exact L.mono.monotoneOn ⟨le_rfl, h0⟩ hr hr.1, by rw [← L.one]; exact L.mono.monotoneOn hr ⟨h0, le_rfl⟩ hr.2⟩
  · have := intermediate_value_Icc h0 L.cont; rwa [L.zero, L.one] at this

/-- The inverse clock. -/
theorem inverse : ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc T T') ∧ StrictMonoOn ρ (Icc T T') ∧ (∀ t ∈ Icc T T', ρ t ∈ Icc 0 r₁ ∧ ζ (ρ t) = t) ∧ ∀ r ∈ Icc 0 r₁, ρ (ζ r) = r := by
  have h1 : ∀ t ∈ Icc T T', Function.invFunOn ζ (Icc 0 r₁) t ∈ Icc 0 r₁ ∧ ζ (Function.invFunOn ζ (Icc 0 r₁) t) = t := fun t ht => by
    rw [← L.img] at ht; exact ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht⟩
  have h2 := N66_1Fin.cont_inv isCompact_Icc L.cont L.mono.injOn
  rw [L.img] at h2
  exact ⟨_, h2, fun x hx y hy hxy => (L.mono.lt_iff_lt (h1 x hx).1 (h1 y hy).1).1 (by rwa [(h1 x hx).2, (h1 y hy).2]), h1, fun r hr => L.mono.injOn.leftInvOn_invFunOn hr⟩

theorem lt : T < T' := by rw [← L.zero, ← L.one]; exact L.mono ⟨le_rfl, L.mem.1.le⟩ ⟨L.mem.1.le, le_rfl⟩ L.mem.1

theorem seen {t : ℝ} (hR : R.Simple) (ht : t ∈ Ioc T T') : R.run t ∉ (R.part 0 T).trace := fun hm => by
  rw [N47_3Fin.trace_part R le_rfl L.zero_le (L.lt.le.trans L.le_one)] at hm
  obtain ⟨s, hs, e⟩ := hm
  have := hR ⟨hs.1, hs.2.trans (L.lt.le.trans L.le_one)⟩ ⟨L.zero_le.trans ht.1.le, ht.2.trans L.le_one⟩ e
  rw [this] at hs; exact absurd hs.2 (not_le.2 ht.1)

/-- Over the half-plane the strand is over the half-plane. -/
theorem up (hR : R.Simple) {r : ℝ} (hr : r ∈ Ioc 0 r₁) (hr1 : r < 1) (hH : R.run (ζ r) ∈ half) : stand X r ∈ H := by
  have hrI : r ∈ Icc 0 r₁ := ⟨hr.1.le, hr.2⟩
  have h1 := L.run r hrI hr1
  have h2 := N62_8Fin.stand_up L.good ⟨hr.1.le, hr1⟩
  refine lt_of_le_of_ne h2 fun e => ?_
  have h3 : stand X r = ((stand X r).re : ℂ) := Complex.ext rfl (by rw [← e]; simp)
  have h4 : (stand X r).re ≠ 0 := fun e' => by
    rw [e', Complex.ofReal_zero, ← N62_8Fin.stand_zero L.good] at h3
    exact hr.1.ne' (N62_8Fin.stand_inj L.good ⟨hr.1.le, hr1⟩ ⟨le_rfl, one_pos⟩ h3)
  obtain ⟨s, hs⟩ := N19_2.exists_side h4
  have h5 := L.slit.bd s _ hs
  rw [← h3] at h5
  rcases h5 with h5 | ⟨h5, -⟩
  · have h6 : pt (f (stand X r)) ∈ (R.part 0 T).trace := h5
    rw [← h1] at h6
    refine L.seen hR ⟨?_, ?_⟩ h6
    · rw [← L.zero]; exact L.mono ⟨le_rfl, L.mem.1.le⟩ hrI hr.1
    · rw [← L.one]; exact L.mono.monotoneOn hrI ⟨L.mem.1.le, le_rfl⟩ hr.2
  · rw [h1] at hH
    obtain ⟨z, hz, e'⟩ := hH
    have h7 : z = f (stand X r) := OnePoint.coe_injective e'
    rw [h7] at hz; exact (ne_of_gt (show 0 < (f (stand X r)).im from hz)) h5

/-- **The heights on a leg.** -/
theorem bank (hR : R.Simple) (hst : R.start = pt 0) (hfin : pole ∉ (R.part 0 T).trace) {β : ℝ → ℝ → ℝ} (hβ : SecantLift R β) {t : ℝ} (ht : t ∈ Ioo T T')
    (hH : R.run t ∈ half) : Banked k h ⟨Ioo 0 1, crv R, β, -i.θ * chi k⟩ t := by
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
  obtain ⟨J, j1, j2, j3⟩ := joint hP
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
  -- the heights of the strand
  have hX0 : stand X (ρ t) ∈ H := L.up hR ⟨r0, r1.le⟩ (a1.trans r21) (by rw [m2]; exact hH)
  have b1 := hg.banked (ρ t) ⟨r0, a1.trans r21⟩ (by rw [N62_8Fin.stand_pt hg ⟨r0.le, a1.trans r21⟩]; exact ⟨_, hX0, rfl⟩)
  have b2 := N53_1Fin.up_banked (c := -(i.θ * chi k)) b1
  rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero] at b2
  have b3 : N53_1Fin.up (-(i.θ * chi k)) (boundaryPassage k 0 X.path) = ⟨Ioo 0 1, stand X, (boundaryPassage k 0 X.path).arg, -i.θ * chi k⟩ := by
    show (⟨_, _, _, _⟩ : Passage) = _
    congr 1
    show -(0 : ℝ) * chi k + -(i.θ * chi k) = _
    ring
  rw [b3] at b2
  -- the times near `t`
  have hρc : ContinuousAt ρ t := c1.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hXc : ContinuousAt (stand X) (ρ t) := (N62_8Fin.stand_cont hg).continuousAt (Ico_mem_nhds r0 (a1.trans r21))
  have near : ∀ᶠ s in 𝓝 t, stand X (ρ s) ∈ H ∧ ρ s ∈ Ioo 0 r₂ ∧ s ∈ Ioo T T' :=
    ((hXc.comp hρc).eventually (N59_2Fin.isOpen_uh.mem_nhds hX0)).and ((hρc.eventually (Ioo_mem_nhds r0 a1)).and (Ioo_mem_nhds ht.1 ht.2))
  refine N62_8Fin.banked_carry (V := hWin) (W := hWin) (O := hWin) (c := 0) (h' := coordField hWin f θ (chi k) h) (f := f) (T := J) (β := θ) (I := {s | stand X (ρ s) ∈ H ∧ ρ s ∈ Ioo 0 r₂ ∧ s ∈ Ioo T T'})
    le_rfl hP.hol hP.inj hP.up hP.lift.1 j4 j5 ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ near rfl b2
  · rw [N25_2Pin.shift_zero]; exact N21_2.restrictField_self _
  · exact fun s hs => ⟨hT0.trans_lt hs.2.2.1, hs.2.2.2.trans_le hT1⟩
  · exact fun s hs => ⟨hs.2.1.1, hs.2.1.2.trans r21⟩
  · exact c2.mono fun s hs => Ioo_subset_Icc_self hs.2.2
  · exact c1.mono fun s hs => Ioo_subset_Icc_self hs.2.2
  · intro s hs
    refine ⟨hs.1, ?_⟩
    rw [← ln _ (Ioo_subset_Icc_self hs.2.1), (c3 s (Ioo_subset_Icc_self hs.2.2)).2]
  · intro s hs v hv hsv
    have e1 := turn hs.2.1.1.le (c2 (Ioo_subset_Icc_self hs.2.2) (Ioo_subset_Icc_self hv.2.2) hsv) hv.2.1.2.le hv.1
    rw [(c3 s (Ioo_subset_Icc_self hs.2.2)).2, (c3 v (Ioo_subset_Icc_self hv.2.2)).2] at e1
    show -i.θ * chi k + 0 + chi k * β s v = -i.θ * chi k + chi k * ((boundaryPassage k 0 X.path).arg (ρ s) (ρ v) + J (stand X (ρ s)) (stand X (ρ v)))
    rw [e1]; ring

/-- **One value at the contacts of a leg**, off countably many times. -/
theorem value (hR : R.Simple) : ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo T T', t ∉ E → ∀ Ξ A r σ κ, N66_1Fin.Disc (crv R) t Ξ A r σ κ →
    ∃ v, ∃ r' ∈ Ioc 0 r, boundaryValue (coordField (hCap r') Ξ A (chi k) h) (Ioo (-r') r') v := by
  have hP := L.slit.plate
  have hg := L.good
  obtain ⟨ρ, c1, c2, c3, c4⟩ := L.inverse
  obtain ⟨τ, D, hrun⟩ := N62_8Fin.stage_clock L.test.reg L.test.life 0
  have h01 : (0 : ℝ) ∈ Icc 0 r₁ := ⟨le_rfl, L.mem.1.le⟩
  have h11 : r₁ ∈ Icc 0 r₁ := ⟨L.mem.1.le, le_rfl⟩
  have hρ1 : ∀ t ∈ Ioo T T', ρ t ∈ Ioo 0 r₁ := fun t ht => ⟨by rw [← c4 0 h01, L.zero]; exact c2 ⟨le_rfl, L.lt.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1, by
    conv_rhs => rw [← c4 r₁ h11, L.one]
    exact c2 ⟨ht.1.le, ht.2.le⟩ ⟨L.lt.le, le_rfl⟩ ht.2⟩
  have hη : ∀ r ∈ Ico (0 : ℝ) 1, stand X r = X.η (τ r) := fun r hr => OnePoint.coe_injective ((N62_8Fin.stand_pt hg hr).symm.trans (hrun r hr))
  have pl : ∀ r ∈ Icc 0 r₁, r < 1 → R.run (ζ r) = pt (crv R (ζ r)) ∧ crv R (ζ r) = f (X.η (τ r)) := fun r hr hr1 => by
    have h1 := L.run r hr hr1
    rw [hη r ⟨hr.1, hr1⟩] at h1
    have h2 : crv R (ζ r) = f (X.η (τ r)) := by unfold crv; rw [h1]; rfl
    exact ⟨by rw [h2]; exact h1, h2⟩
  have key : ∀ i' j' : ℝ, T < i' → j' < T' → i' ≤ j' → N66_1Fin.Strand C k h (crv R) i' j' f θ X w (shift (coordField hWin f θ (chi k) h) (i.θ * chi k)) (i.θ * chi k) 0
      {z | pt z ∈ (R.part 0 T).trace} (f 0) fun t => τ (ρ t) := fun i' j' hi hj hij => by
    have hs : Icc i' j' ⊆ Ioo T T' := fun t ht => ⟨hi.trans_le ht.1, ht.2.trans_lt hj⟩
    have hρI : ∀ t ∈ Icc i' j', ρ t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨(hρ1 t (hs ht)).1.le, (hρ1 t (hs ht)).2.trans_le L.mem.2⟩
    have hcr : ∀ t ∈ Icc i' j', R.run t = pt (crv R t) ∧ crv R t = f (X.η (τ (ρ t))) := fun t ht => by
      obtain ⟨h1, h2⟩ := c3 t (Ioo_subset_Icc_self (hs ht))
      have := pl (ρ t) h1 (hρI t ht).2
      rwa [h2] at this
    refine ⟨L.slit, L.test, ?_, ?_, ?_, fun t ht => D.lt _ (hρI t ht), fun t ht => (hcr t ht).2, fun v hv => ?_, fun t ht hm => ?_, fun t ht t' ht' e => ?_⟩
    · exact (N53_1Fin.coord_sh hP.hol hP.inj hP.up hP.lift.1 _ _ _).symm
    · exact D.cont.comp (c1.mono fun t ht => Ioo_subset_Icc_self (hs ht)) hρI
    · exact fun t ht t' ht' htt => D.mono (hρI t ht) (hρI t' ht') (c2 (Ioo_subset_Icc_self (hs ht)) (Ioo_subset_Icc_self (hs ht')) htt)
    · have hj' : j' ∈ Icc i' j' := ⟨hij, le_rfl⟩
      obtain ⟨r, hr, rfl⟩ := D.surj v ((ENNReal.coe_le_coe.2 hv).trans_lt (D.lt _ (hρI j' hj')))
      have hrj : r ≤ ρ j' := by
        by_contra hc
        exact absurd hv (not_le.2 (D.mono (hρI j' hj') hr (not_le.1 hc)))
      have hr1 : r ∈ Icc 0 r₁ := ⟨hr.1, hrj.trans (hρ1 j' (hs hj')).2.le⟩
      have h1 : ζ r ∈ Icc T T' := by rw [← L.img]; exact ⟨r, hr1, rfl⟩
      exact ⟨ζ r, ⟨L.zero_le.trans h1.1, h1.2.trans L.le_one⟩, (pl r hr1 hr.2).2⟩
    · refine L.seen hR ⟨(hs ht).1, (hs ht).2.le⟩ ?_
      rw [(hcr t ht).1]; exact hm
    · have h1 : ∀ t ∈ Icc i' j', t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨L.zero_le.trans (hs ht).1.le, (hs ht).2.le.trans L.le_one⟩
      exact hR (h1 t ht) (h1 t' ht') (by rw [(hcr t ht).1, (hcr t' ht').1, e])
  refine ⟨⋃ q : ℚ × ℚ, if T < q.1 ∧ (q.2 : ℝ) < T' ∧ (q.1 : ℝ) ≤ q.2 then N66_1Fin.sbad (crv R) q.1 q.2 f X w else ∅, countable_iUnion fun q => ?_, fun t ht hn Ξ A r σ κ hD => ?_⟩
  · split_ifs with hq
    · exact N66_1Fin.sbad_countable (key _ _ hq.1 hq.2.1 hq.2.2).one
    · exact countable_empty
  · obtain ⟨p, p1, p2⟩ := exists_rat_btwn ht.1
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn ht.2
    refine N66_1Fin.strand_read (key _ _ p1 q2 (p2.trans q1).le) hD ⟨p2, q1⟩ fun hb => hn (mem_iUnion.2 ⟨(p, q), ?_⟩)
    rw [ite_eq_left ⟨p1, q2, (p2.trans q1).le⟩]; exact hb

end Leg

end IGBlueprint.Lib.N72_6Fin
