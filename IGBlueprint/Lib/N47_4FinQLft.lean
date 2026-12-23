import IGBlueprint.Lib.N47_4FinQBra
import IGBlueprint.Lib.N47_4FinDefs
import IGBlueprint.Lib.N1_1LiftChart

/-!
# Node 47.4: `LiftStep`

For `8 ≤ K` the closed band is the trace of its path. The path ends at the target zero, a contact, so it is there only at the end. The
logarithm has a branch on the band without zero (`Down`), it goes to infinity at zero, and the band goes over (`pre_map`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Pre pre_of_ordered pre_map closed_map disks_eq ordered_of Emb disk_closed trace_closed pole_cdisc mem_cdisc pt_value finite_of run_mem mem0 mem1 lift lift_pt lift_zero)

/-- A contact is visited at one time only. -/
theorem visit_one {X : Curve} {z : Sph} (h : X.visits z = 1) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h1 : X.run s = z)
    (h2 : X.run t = z) : s = t := by
  obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h
  have h3 : s ∈ X.times z := ⟨hs, h1⟩
  have h4 : t ∈ X.times z := ⟨ht, h2⟩
  rw [hx] at h3 h4
  exact h3.trans h4.symm

/-- **The lift of a band which ends at the target.** -/
theorem liftStep : LiftStep := by
  intro K Z X u hK hu hZ hstart hfin j
  have hpre := pre_of_ordered hZ.1
  obtain ⟨hord, -, hsub, hfull⟩ := hZ
  have hXK : X.trace = Z.closed := hfull hK
  have hc : IsClosed Z.closed := hord.2.2.2.2.2.2.2.2.2.2.1
  have hn : IsConnected Z.closedᶜ := hord.2.2.2.2.2.2.2.2.2.2.2.1
  have hfront : frontier Z.closed = Z.rim := hord.2.2.2.2.2.2.2.2.2.2.2.2
  have hp : pole ∉ Z.closed := fun h => pole_cdisc (hsub h)
  have h0L : ∀ s, (Z s).run 0 = pt 0 := fun s => ((hord.1 s).2.1).trans hfin
  have h0c : pt 0 ∈ Z.contacts := ⟨⟨0, mem0, h0L .left⟩, ⟨0, mem0, h0L .right⟩⟩
  have h0r : pt 0 ∈ Z.rim := Or.inl h0c.1
  set γ : ℝ → ℂ := fun t => value (X.run t) with hγ
  have hrunK : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ Z.closed := fun t ht => trace_closed hpre (run_mem X ht)
  have hγpt : ∀ t ∈ Icc (0 : ℝ) 1, pt (γ t) = X.run t := fun t ht => pt_value (finite_of hp (hrunK t ht))
  have himgK : pt '' (γ '' Icc 0 1) = Z.closed := by
    rw [image_image, ← hXK]; exact image_congr hγpt
  have hdown : Down γ := by
    refine ⟨fun t ht => ?_, ?_, fun t ht e => ?_, by rw [himgK]; exact hn.isPreconnected, ?_, fun t ht => ?_⟩
    · exact (N8_2Fin.continuousAt_value_WS (finite_of hp (hrunK t ht))).comp_continuousWithinAt
        (N17_2Window.continuous_run X).continuousWithinAt
    · show value X.finish = 0; rw [hfin]; rfl
    · have h1 : X.run t = pt 0 := by rw [← hγpt t ⟨ht.1, ht.2.le⟩, e]
      exact ht.2.ne (visit_one (hord.2.2.2.2.2.2.2.2.1 _ h0c) ⟨ht.1, ht.2.le⟩ mem1 h1 hfin)
    · rw [himgK]
      rw [← hfront, frontier_eq_closure_inter_closure] at h0r
      exact h0r.2
    · have := hsub (hrunK t ht)
      rw [← hγpt t ht] at this
      exact mem_cdisc.1 this
  set z₀ := cis (2 * u.arg) with hz₀
  have hγ0 : γ 0 = z₀ := by show value X.start = z₀; rw [hstart]; rfl
  set w₀ : ℂ := ((2 * u.arg + j * fullTurn : ℝ) : ℂ) * Complex.I with hw₀
  have hexpw : Complex.exp w₀ = z₀ := by
    have e : w₀ = ((2 * u.arg : ℝ) : ℂ) * Complex.I + j * (2 * π * Complex.I) := by
      rw [hw₀, fullTurn]; push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; rfl
  obtain ⟨L, hLc, hLe, hL0⟩ := hdown.exists_tail_branch (hexpw.trans hγ0.symm)
  set E : Set ℂ := γ '' Icc 0 1 with hE
  have hEi : pt '' E = Z.closed := himgK
  set l := lift L with hl
  have hval : ∀ x ∈ Z.closed, pt (value x) = x ∧ value x ∈ E := fun x hx => by
    have h1 := pt_value (finite_of hp hx)
    refine ⟨h1, ?_⟩
    rw [← hEi] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact hz
  have hval0 : ∀ x ∈ Z.closed \ {pt 0}, value x ∈ E \ {0} := fun x hx =>
    ⟨(hval x hx.1).2, fun e => hx.2 (by rw [← (hval x hx.1).1, show value x = 0 from e]; rfl)⟩
  have hlF : ∀ x ∈ Z.closed \ {pt 0}, l x = pt (L (value x)) := fun x hx => by
    conv_lhs => rw [← (hval x hx.1).1]
    exact lift_pt (hval0 x hx).2
  have hl0 : l (pt 0) = pole := lift_zero L
  have hlinv : ∀ x ∈ Z.closed \ {pt 0}, pt (Complex.exp (L (value x))) = x := fun x hx => by
    rw [hLe _ (hval0 x hx), (hval x hx.1).1]
  have hinj : InjOn l Z.closed := by
    intro x hx y hy e
    by_cases h1 : x = pt 0 <;> by_cases h2 : y = pt 0
    · rw [h1, h2]
    · rw [h1, hl0, hlF y ⟨hy, h2⟩] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
    · rw [h2, hl0, hlF x ⟨hx, h1⟩] at e; exact absurd e (OnePoint.coe_ne_infty _)
    · rw [hlF x ⟨hx, h1⟩, hlF y ⟨hy, h2⟩] at e
      rw [← hlinv x ⟨hx, h1⟩, ← hlinv y ⟨hy, h2⟩, OnePoint.coe_injective e]
  have hcont : ContinuousOn l Z.closed := by
    intro x hx
    by_cases h1 : x = pt 0
    · subst h1
      have hv : ContinuousAt value (pt 0) := N8_2Fin.continuousAt_value_WS (finite_of hp hx)
      rw [ContinuousWithinAt, hl0]
      have hd : Z.closed = insert (pt 0) (Z.closed \ {pt 0}) := by rw [insert_sdiff_singleton, insert_eq_of_mem hx]
      rw [hd, nhdsWithin_insert, tendsto_sup]
      refine ⟨by rw [tendsto_pure_left]; intro s hs; rw [hl0]; exact mem_of_mem_nhds hs, ?_⟩
      refine Tendsto.congr' (f₁ := fun x => pt (L (value x))) (by
        filter_upwards [self_mem_nhdsWithin] with x hx using (hlF x hx).symm) ?_
      refine N1_1.tendsto_pole_of_norm ?_
      have h2 : Tendsto (fun x => ‖value x‖) (𝓝[Z.closed \ {pt 0}] pt 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (continuous_norm.tendsto (value (pt 0))).comp (hv.tendsto.mono_left (nhdsWithin_le_nhds (s := Z.closed \ {pt 0})))
          rwa [show ‖value (pt 0)‖ = 0 from norm_zero] at this
        · filter_upwards [self_mem_nhdsWithin] with x hx using norm_pos_iff.2 (hval0 x hx).2
      refine tendsto_atTop_mono' _ ?_ (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2))
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h3 : ‖value x‖ = Real.exp (L (value x)).re := by rw [← Complex.norm_exp, hLe _ (hval0 x hx)]
      show -Real.log ‖value x‖ ≤ _
      rw [h3, Real.log_exp]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    · have h2 : ContinuousWithinAt (fun x => pt (L (value x))) (Z.closed \ {pt 0}) x :=
        (OnePoint.continuous_coe.continuousAt).comp_continuousWithinAt
          ((hLc _ (hval0 x ⟨hx, h1⟩)).comp (N8_2Fin.continuousAt_value_WS (finite_of hp hx)).continuousWithinAt fun y hy => hval0 y hy)
      have h3 := h2.congr hlF (hlF x ⟨hx, h1⟩)
      exact h3.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds h1))
  have hUin : ∀ C ∈ Z.disks, ∀ z, pt z ∈ C.U → E \ {0} ∈ 𝓝 z := fun C hC z hz => by
    have hUo : IsOpen C.U := by
      obtain ⟨f, hf, -⟩ := hC.2.2.2
      exact hf.1.1.1.2.1.1
    refine mem_of_superset ((hUo.preimage OnePoint.continuous_coe).mem_nhds hz) fun w hw => ?_
    refine hval0 (pt w) ⟨disk_closed hC (subset_closure hw), fun e => ?_⟩
    have h1 : pt 0 ∈ interior Z.closed := interior_maximal (subset_closure.trans (disk_closed hC)) hUo (show pt 0 ∈ C.U from e ▸ hw)
    rw [← hfront] at h0r
    exact h0r.2 h1
  have hemb : Emb l Z Z.disks := by
    refine ⟨hcont, hinj, fun C hC h => hp (disk_closed hC (subset_closure h)), fun C hC z hz => ?_⟩
    have hEn := hUin C hC z hz
    have hz1 := mem_of_mem_nhds hEn
    refine ⟨by rw [show l (pt z) = pt (L z) from lift_pt hz1.2]; exact OnePoint.coe_ne_infty _, ?_⟩
    have hd : DifferentiableAt ℂ L z :=
      (HasDerivAt.of_local_left_inverse (hLc.continuousAt hEn) (Complex.hasDerivAt_exp _) (Complex.exp_ne_zero _)
        (by filter_upwards [hEn] with w hw using hLe w hw)).differentiableAt
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hEn] with w hw
    show value (l (pt w)) = L w
    rw [show l (pt w) = pt (L w) from lift_pt hw.2]; rfl
  have hpm := pre_map hpre hemb
  have hcm := closed_map hpre hemb
  have himg : (l '' Z.closed)ᶜ = pt '' (Down.Free γ L) := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨fun h => absurd ⟨pt 0, Or.inr h0r, hl0⟩ h, ?_⟩
      rintro ⟨z, -, e⟩; exact absurd e (OnePoint.coe_ne_infty _)
    | coe w =>
      constructor
      · intro h
        refine ⟨w, ?_, rfl⟩
        rintro ⟨z, hz, rfl⟩
        refine h ⟨pt z, ?_, lift_pt hz.2⟩
        rw [← hEi]; exact ⟨z, hz.1, rfl⟩
      · rintro ⟨w', hw', e⟩ ⟨x, hx, e'⟩
        obtain rfl : w' = w := OnePoint.coe_injective e
        by_cases h1 : x = pt 0
        · rw [h1, hl0] at e'; exact OnePoint.coe_ne_infty _ e'.symm
        · rw [hlF x ⟨hx, h1⟩] at e'
          exact hw' ⟨value x, hval0 x ⟨hx, h1⟩, OnePoint.coe_injective e'⟩
  have hYc : IsClosed (Z.projected l).closed := by
    rw [hcm]; exact (hc.isCompact.image_of_continuousOn hcont).isClosed
  have hYn : IsConnected (Z.projected l).closedᶜ := by
    rw [hcm, himg]; exact (hdown.tail_conn hLc hLe).image _ OnePoint.continuous_coe.continuousOn
  refine ⟨l, ?_, hl0, hcont, hinj, fun z hz => ?_, ordered_of hpm hYc hYn, hcm, fun h => absurd (Or.inr h0r) h, disks_eq hpm⟩
  · have hz0 : z₀ ≠ 0 := by rw [← hexpw]; exact Complex.exp_ne_zero _
    rw [hstart, show l (pt z₀) = pt (L z₀) from lift_pt hz0, ← hγ0, hL0]
  · rw [hlF z hz]
    exact ⟨OnePoint.coe_ne_infty _, hlinv z hz⟩

end IGBlueprint.Lib.N47_4Fin
