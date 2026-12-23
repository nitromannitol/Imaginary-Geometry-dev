import IGBlueprint.Lib.N32_3FinCl
import IGBlueprint.Lib.N30_4FinFldB

/-!
# Node 32.3: the wall splitting for the canonical sample

`on_known`: the order of the seeds on one side of the contour is known from the two rays and the field on that side. `walls`: the
clause `wallSplit` of the frozen statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N32_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full Thru zero_mem_dy rays_rep orderStep)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {z : ℂ} {L R : PlaneField → Ray}

/-- The rays do not change when a multiple of the period is added to the field. -/
theorem rays_shift (hk : flowing k) (θ : ℝ) (h : PlaneField) (m : ℤ) :
    rays F θ (shift h (m * (sd k).r)) = rays F θ h := by
  rw [← rays_rep hk θ (shift h _), reduce_shift_int, rays_rep hk]

theorem rays_gfld (hk : flowing k) (θ : ℝ) (h : PlaneField) : rays F θ (gfld k L h) = rays F θ h :=
  rays_shift hk θ h _

theorem aem_decide {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω} (h : NullMeasurableSet E P) :
    AEMeasurable (fun x => decide (x ∈ E)) P := by
  obtain ⟨t, -, ht, hte⟩ := h.exists_measurable_superset_ae_eq
  refine ⟨fun x => decide (x ∈ t), measurable_to_bool (by
    have : (fun x => decide (x ∈ t)) ⁻¹' {true} = t := by ext x; simp
    rw [this]; exact ht), ?_⟩
  filter_upwards [hte] with x hx
  exact decide_eq_decide.2 (iff_of_eq hx.symm)

theorem lt_congr {e e₁ : ℂ → PlaneRay} {u w : ℂ} (hu : e u = e₁ u) (hw : e w = e₁ w) : Lt e u w ↔ Lt e₁ u w := by
  unfold Lt Idx cv pth
  rw [hu, hw]

namespace Good

variable {h : PlaneField}

/-- The two sides are the parts of the complement of the two rays. -/
theorem parts (s1 : SideStep) (g : Good k F z L R h) (w : Fin 0 → ℂ) (s : Side) :
    Parts (off (rays F (π / 2) h) (rays F (-π / 2) h) z w) ((ctr k h).openSide z s) ((ctr k h).openSide z s.opp) := by
  obtain ⟨d, hd⟩ := g.world.alt z mem_z
  obtain ⟨a1, a2, -, a4, a5⟩ := g.sides s1 hd
  have ho : points (off (rays F (π / 2) h) (rays F (-π / 2) h) z w) =
      Lf (rays F (π / 2) h) (rays F (-π / 2) h) d z ∪ Rt (rays F (π / 2) h) (rays F (-π / 2) h) d z := by
    show interior _ = _
    rw [iUnion_of_empty, union_empty, ← a4]
    exact ((open_lf g.world mem_z d).union (open_rt g.world mem_z d)).interior_eq
  unfold Parts
  rw [ho]
  cases s with
  | left =>
    show _ = _ ∪ points ((ctr k h).openSide z .right) ∧ Disjoint _ (points ((ctr k h).openSide z .right))
    rw [a1, a2]; exact ⟨rfl, a5⟩
  | right =>
    show _ = _ ∪ points ((ctr k h).openSide z .left) ∧ Disjoint _ (points ((ctr k h).openSide z .left))
    rw [a1, a2]; exact ⟨union_comm _ _, a5.symm⟩

/-- The rays from seeds of one side do not meet the other side. -/
theorem confine (s1 : SideStep) (s5 : ConfineStep) (g : Good k F z L R h) (s : Side) {n : ℕ} {w : Fin n → ℂ}
    (hw : ∀ i, w i ∈ dyadicSeeds ⊤ ∧ w i ∈ points ((ctr k h).openSide z s)) :
    points ((ctr k h).openSide z s.opp) ⊆ points (off (rays F (π / 2) h) (rays F (-π / 2) h) z w) ∧
      points (off (rays F (π / 2) h) (rays F (-π / 2) h) z w) ⊆
        points (off (rays F (π / 2) h) (rays F (-π / 2) h) z (Fin.elim0 : Fin 0 → ℂ)) := by
  obtain ⟨d, hd⟩ := g.world.alt z mem_z
  obtain ⟨a1, a2, -, a4, a5⟩ := g.sides s1 hd
  have W := g.world
  refine ⟨?_, interior_mono (compl_subset_compl.2 (union_subset_union_right _ ?_))⟩
  · refine ((ctr k h).openSide z s.opp).isOpen.subset_interior_iff.2 fun p hp h' => ?_
    have h1 : p ∉ tr (pth (rays F (π / 2) h) z) z ∪ tr (pth (rays F (-π / 2) h) z) z := by
      have : p ∈ Lf (rays F (π / 2) h) (rays F (-π / 2) h) d z ∪ Rt (rays F (π / 2) h) (rays F (-π / 2) h) d z := by
        cases s with
        | left => exact Or.inr (a2 ▸ hp)
        | right => exact Or.inl (a1 ▸ hp)
      rw [a4] at this; exact this
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h'.resolve_left h1)
    have hm := dy_sub z (hw i).1
    cases s with
    | left =>
      have h2 : p ∈ Rt (rays F (π / 2) h) (rays F (-π / 2) h) d z := a2 ▸ hp
      have h3 := (s5 k _ _ _ W z mem_z d hd _ hm).1 (lt_of_lf W hm mem_z hd (a1 ▸ (hw i).2)) hi
      exact (a5.closure_left (open_rt W mem_z d)).le_bot ⟨h3, h2⟩
    | right =>
      have h2 : p ∈ Lf (rays F (π / 2) h) (rays F (-π / 2) h) d z := a1 ▸ hp
      have h3 := (s5 k _ _ _ W z mem_z d hd _ hm).2 (lt_of_rt W hm mem_z hd (a2 ▸ (hw i).2)) hi
      exact (a5.symm.closure_left (open_lf W mem_z d)).le_bot ⟨h3, h2⟩
  · rw [iUnion_of_empty]; exact empty_subset _

end Good

section Walls

variable (hk : flowing k) (hF : PlaneVersion (sd k) F) (hl : Smp k z (π / 2) L) (hr : Smp k z (-π / 2) R)
include hk hF hl hr

theorem side_read (s1 : SideStep) (s3 : MeasStep) (s7 : KernelStep) (s : Side) :
    Recovers (plaw (sd k)) (recd L R) (fun h => (ctr k h).openSide z s) := by
  have hP := isProb_plaw (good hk)
  exact (s7 hk hF z L R hl hr).2.1.recovers N2_3.measurable_wcode N2_3.measurable_wdec N2_3.wdec_wcode (std_plaw k)
    (side_meas hk hF hl hr s3 s).2 (good_ae hk hF hl hr) fun h g h' g' e => g.side_congr s1 g' e s

/-- The kernel for the two rays. -/
theorem ker_two (s7 : KernelStep) : ∃ M : PlaneField → PlaneField, Ker (plaw (sd k)) (recd L R) (gfld k L) M
    (fun h => off (rays F (π / 2) h) (rays F (-π / 2) h) z (Fin.elim0 : Fin 0 → ℂ)) ∧
    ∀ᵐ h ∂plaw (sd k), HarmonicDist (M h) (points (off (rays F (π / 2) h) (rays F (-π / 2) h) z (Fin.elim0 : Fin 0 → ℂ))) := by
  obtain ⟨Y, _, Q, M, h1, h2, -, h4, h5⟩ := (s7 hk hF z L R hl hr).2.2 0 Fin.elim0
  have h2 := h2 rfl
  have e : readSigma (plaw (sd k)) (recd L R) = readSigma (plaw (sd k)) Q := by
    obtain ⟨-, a, ha, hae⟩ := id h1
    obtain ⟨-, b, hb, hbe⟩ := id h2
    exact le_antisymm (N42_1Fin.readSigma_mono_of ha (hae.mono fun _ h => h.symm))
      (N42_1Fin.readSigma_mono_of hb (hbe.mono fun _ h => h.symm))
  exact ⟨M, ⟨Recovers.trans h2 h4.mean, Recovers.trans h2 h4.dom, h4.adm, e ▸ h4.law⟩, h5⟩

/-- **The order of the seeds on one side is known from the two rays and the field on that side.** -/
theorem on_known (s1 : SideStep) (s3 : MeasStep) (s5 : ConfineStep) (s6 : SplitStep) (s7 : KernelStep) (s : Side) {u w : ℂ}
    (hu : u ∈ dyadicSeeds ⊤) (hw : w ∈ dyadicSeeds ⊤) : Known (plaw (sd k))
      (readSigma (plaw (sd k)) (Seen (recd L R) (fun h => (ctr k h).openSide z s) (gfld k L)))
      {h | On (rays F (π / 2) h) z s u w} := by
  have hP := isProb_plaw (good hk)
  have hG := good_ae hk hF hl hr
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have hA := side_read hk hF hl hr s1 s3 s7
  obtain ⟨hH, -, hker⟩ := s7 hk hF z L R hl hr
  obtain ⟨M, hM, -⟩ := ker_two hk hF hl hr s7
  obtain ⟨Y, _, Q, N, h1, -, h3, h4, -⟩ := hker 2 ![u, w]
  set E₀ : Set PlaneField := {h | u ∈ points ((ctr k h).openSide z s) ∧ w ∈ points ((ctr k h).openSide z s)} with hE₀
  set E₁ : Set PlaneField := {h | Lt (rays F (π / 2) h) u w} with hE₁
  have hZ : AEMeasurable (recd L R) (plaw (sd k)) := (hA s).1
  have hE : ∀ᵐ h ∂plaw (sd k), h ∈ {h | On (rays F (π / 2) h) z s u w} ↔ h ∈ E₁ ∧ h ∈ E₀ := by
    filter_upwards [hG] with h g
    exact g.on_iff s1 s hu hw
  -- the part read from the sides
  have r0 : Recovers (plaw (sd k)) (recd L R) fun h => decide (h ∈ E₀) := by
    refine Recovers.trans (hA s) ⟨?_, fun V => decide (u ∈ points V ∧ w ∈ points V), ?_, ae_of_all _ fun h => rfl⟩
    · exact (side_meas hk hF hl hr s3 s).2
    · refine measurable_to_bool ?_
      have : (fun V : Window => decide (u ∈ points V ∧ w ∈ points V)) ⁻¹' {true} =
          {V : Window | {u} ⊆ points V} ∩ {V : Window | {w} ⊆ points V} := by
        ext V; simp [points]
      rw [this]
      exact (N2_3.measurableSet_subset_window isCompact_singleton).inter
        (N2_3.measurableSet_subset_window isCompact_singleton)
  have m1 : AEMeasurable (fun h => decide (h ∈ E₁)) (plaw (sd k)) := aem_decide (orderStep hk hF u hu w hw)
  -- the order is read from the larger record
  have r1 : Recovers (plaw (sd k)) Q fun h => decide (h ∈ E₁) :=
    h3.recovers measurable_id measurable_id (fun _ => rfl) (std_plaw k) m1 (D := univ) (ae_of_all _ fun _ => trivial)
      fun h _ h' _ e => decide_eq_decide.2 (lt_congr (congrFun e 0) (congrFun e 1))
  -- and from the field
  have r2 : Recovers (plaw (sd k)) (gfld k L) fun h => decide (h ∈ E₁) :=
    recovers_std (std_plaw k) hH m1 (D := univ) (ae_of_all _ fun _ => trivial) fun h _ h' _ e => by
      refine decide_eq_decide.2 ?_
      show Lt (rays F (π / 2) h) u w ↔ Lt (rays F (π / 2) h') u w
      rw [← rays_gfld (L := L) hk _ h, ← rays_gfld (L := L) hk _ h', e]
  have comb : ∀ {X : Type} [MeasurableSpace X] {T : PlaneField → X}, Recovers (plaw (sd k)) T (fun h => decide (h ∈ E₁)) →
      Recovers (plaw (sd k)) T (recd L R) → Known (plaw (sd k)) (readSigma (plaw (sd k)) T)
        {h | On (rays F (π / 2) h) z s u w} := fun {X _ T} a b => by
    refine (known_iff_recovers a.1).2 ?_
    refine recovers_ae (Recovers.trans (Recovers.pair a (Recovers.trans b r0)) ⟨?_, fun q => q.1 && q.2,
      measurable_of_countable _, ae_of_all _ fun _ => rfl⟩) (ae_eq_refl _) ?_
    · obtain ⟨-, f, hf, hfe⟩ := id r0
      exact m1.prodMk ((hf.comp_aemeasurable hZ).congr hfe)
    · filter_upwards [hE] with h h5
      show (decide _ && decide _) = decide _
      rw [← Bool.decide_and]
      exact decide_eq_decide.2 h5.symm
  have hZH : AEMeasurable (fun h => (recd L R h, gfld k L h)) (plaw (sd k)) := hZ.prodMk hH
  refine s6 (plaw (sd k)) (recd L R) Q (gfld k L) M N _ _ (fun h => (ctr k h).openSide z s)
    (fun h => (ctr k h).openSide z s.opp) _ E₀ hH h1 (hA s) (hA s.opp) hM h4 (hG.mono fun h g => g.parts s1 _ s)
    (comb r1 h1) (comb (Recovers.trans ⟨hZH, Prod.snd, measurable_snd, ae_of_all _ fun _ => rfl⟩ r2)
      ⟨hZH, Prod.fst, measurable_fst, ae_of_all _ fun _ => rfl⟩) ((known_iff_recovers hZ).2 r0)
    (hE.mono fun h h5 h6 => (h5.1 h6).2) ?_
  filter_upwards [hG] with h g h5
  exact g.confine s1 s5 s fun i => by
    fin_cases i
    · exact ⟨hu, h5.1⟩
    · exact ⟨hw, h5.2⟩

/-- The curve on one side is read from the two rays and the field on that side. -/
theorem curve_read (s1 : SideStep) (s3 : MeasStep) (s4 : CodeStep) (s5 : ConfineStep) (s6 : SplitStep) (s7 : KernelStep)
    (s : Side) : Recovers (plaw (sd k)) (Seen (recd L R) (fun h => (ctr k h).openSide z s) (gfld k L))
      (fun h => (ctr k h).side z s) := by
  have hP := isProb_plaw (good hk)
  obtain ⟨q, -, hq⟩ := N31_7Fin.exists_enum_inj
  have hqm : ∀ i, q i ∈ dyadicSeeds ⊤ := fun i => by
    have : q i ∈ N31_2Fin.dy := hq ▸ mem_range_self i
    exact this
  have hA := side_read hk hF hl hr s1 s3 s7 s
  have hS : AEMeasurable (Seen (recd L R) (fun h => (ctr k h).openSide z s) (gfld k L)) (plaw (sd k)) := by
    obtain ⟨-, a, ha, hae⟩ := id hA
    exact N30_4FinFld.aem_off (U := ⊤) hA.1 ha (hae.mono fun _ h => h.symm) (ae_of_all _ fun _ => le_top)
      (s7 hk hF z L R hl hr).1
  let C : PlaneField → ℕ → ℕ → Bool := fun h i j => decide (h ∈ {h | On (rays F (π / 2) h) z s (q i) (q j)})
  have h1 : ∀ i j, Recovers (plaw (sd k)) (Seen (recd L R) (fun h => (ctr k h).openSide z s) (gfld k L))
      fun h => C h i j := fun i j =>
    (known_iff_recovers hS).1 (on_known hk hF hl hr s1 s3 s5 s6 s7 s (hqm i) (hqm j))
  have h2 : Recovers (plaw (sd k)) (Seen (recd L R) (fun h => (ctr k h).openSide z s) (gfld k L)) C :=
    N30_4FinJoi.recovers_pi hS fun i => N30_4FinJoi.recovers_pi hS fun j => h1 i j
  have hC : AEMeasurable C (plaw (sd k)) := by
    obtain ⟨-, a, ha, hae⟩ := id h2
    exact (ha.comp_aemeasurable hS).congr hae
  refine Recovers.trans h2 (recovers_std (std_plaw k) hC (side_meas hk hF hl hr s3 s).1 (good_ae hk hF hl hr)
    fun h g h' g' e => ?_)
  refine s4 k _ _ _ _ _ g.world g'.world (dy_sub z) _ _ _ _ g.full g'.full z Good.mem_z s fun u hu w hw => ?_
  obtain ⟨i, rfl⟩ : u ∈ range q := by rw [hq]; exact hu
  obtain ⟨j, rfl⟩ : w ∈ range q := by rw [hq]; exact hw
  exact decide_eq_decide.1 (congrFun (congrFun e i) j)

/-- **The clause `wallSplit`.** -/
theorem walls (s1 : SideStep) (s3 : MeasStep) (s4 : CodeStep) (s5 : ConfineStep) (s6 : SplitStep) (s6' : HalfStep)
    (s7 : KernelStep) : wallSplit (plaw (sd k)) (recd L R) (gfld k L) (ctr k) z := by
  have hP := isProb_plaw (good hk)
  have hG := good_ae hk hF hl hr
  have hA := side_read hk hF hl hr s1 s3 s7
  obtain ⟨M, hM, hh⟩ := ker_two hk hF hl hr s7
  have hB : ∀ᵐ h ∂plaw (sd k), points (off (rays F (π / 2) h) (rays F (-π / 2) h) z (Fin.elim0 : Fin 0 → ℂ)) =
      points ((ctr k h).openSide z .left) ∪ points ((ctr k h).openSide z .right) :=
    hG.mono fun h g => (g.parts s1 _ .left).1
  refine ⟨hA, M, ⟨hM.law.1, hM.law.2.1, fun φ => (hM.law.2.2 φ).trans ?_⟩, ?_, fun s => ⟨?_, fun φ => ?_⟩⟩
  · filter_upwards [hB] with h h1
    rw [h1]
  · filter_upwards [hB, hh] with h h1 h2
    exact h1 ▸ h2
  · exact curve_read hk hF hl hr s1 s3 s4 s5 s6 s7 s
  · have h1 := s6' (plaw (sd k)) (recd L R) (gfld k L) M _ (fun h => (ctr k h).openSide z s)
      (fun h => (ctr k h).openSide z s.opp) (s7 hk hF z L R hl hr).1 (hA s) (hA s.opp) hM
      (hG.mono fun h g => g.parts s1 _ s) φ
    have h2 := curve_read hk hF hl hr s1 s3 s4 s5 s6 s7 s
    have e : readSigma (plaw (sd k)) (fun h => (Seen (recd L R) (fun h => (ctr k h).openSide z s) (gfld k L) h,
        (ctr k h).side z s)) = readSigma (plaw (sd k)) (Seen (recd L R) (fun h => (ctr k h).openSide z s) (gfld k L)) := by
      obtain ⟨-, a, ha, hae⟩ := id h2
      refine le_antisymm (N42_1Fin.readSigma_mono_of (f := fun q => (q, a q)) (measurable_id.prodMk ha) ?_)
        (N42_1Fin.readSigma_mono_of (f := Prod.fst) measurable_fst (ae_of_all _ fun _ => rfl))
      filter_upwards [hae] with h h3
      rw [h3]
    show ∀ᵐ h ∂plaw (sd k), _ → condExp (readSigma (plaw (sd k)) (fun h =>
      (Seen (recd L R) (fun h => (ctr k h).openSide z s) (gfld k L) h, (ctr k h).side z s))) _ _ h = _
    rw [e]
    exact h1

end Walls

end IGBlueprint.Lib.N32_3Fin
