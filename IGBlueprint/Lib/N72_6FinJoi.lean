import IGBlueprint.Lib.N72_6FinText
import IGBlueprint.Lib.N72_3Fin
import IGBlueprint.Lib.N72_3FinRfl
import IGBlueprint.Lib.N64_8FinDen
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 72.6: the joining disk

`cuts_inj`: two beginnings of the lifted path with the same projection are equal. `joins_unique`: so at most one disk contains the collision. `joins_record`: the current
disk of a record contains it. `joins_mirror`: the reflection keeps this.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem Whole)
open IGBlueprint.Lib.N60_4Fin (ft ft_mem)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N72_3Fin (cj cj_pt flipB)

local notation "I" => unitInterval

/-- A curve which is not constant is not a shorter beginning of its own beginning. -/
theorem pre_inj {B : Curve} (hB : B.start ≠ B.finish) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ∈ I) (hb0 : 0 < b) (h : B.part 0 a = B.part 0 b) : a = b := by
  by_contra hne
  have hlt : a < b := hab.lt_of_ne hne
  set s := a / b with hs
  have hs0 : 0 ≤ s := div_nonneg ha hb0.le
  have hs1 : s < 1 := (div_lt_one hb0).2 hlt
  have hsI : s ∈ I := ⟨hs0, hs1.le⟩
  set c := B.part 0 b with hc
  have h1 : c.part 0 s = c := by
    rw [hc, N1_1.part_part B hb hsI, show b * s = a by rw [hs]; field_simp]; exact h
  have h2 : ∀ u ∈ I, c.run (s * u) = c.run u := fun u hu => by
    conv_rhs => rw [← h1]
    exact (N17_1Fin.part_run c hsI hu).symm
  have h3 : ∀ n : ℕ, ∀ u ∈ I, c.run (s ^ n * u) = c.run u := fun n => by
    induction n with
    | zero => intro u _; rw [pow_zero, one_mul]
    | succ n ih =>
      intro u hu
      rw [pow_succ', mul_assoc, h2 _ ⟨mul_nonneg (pow_nonneg hs0 n) hu.1, (mul_le_of_le_one_left hu.1 (pow_le_one₀ hs0 hs1.le)).trans hu.2⟩, ih u hu]
  have h4 : ∀ u ∈ I, c.run u = c.run 0 := fun u hu => by
    have h5 : Tendsto (fun n : ℕ => c.run (s ^ n * u)) atTop (𝓝 (c.run 0)) := by
      have h6 := (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).mul_const u
      rw [zero_mul] at h6
      exact ((N17_2Window.continuous_run c).tendsto 0).comp h6
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h3 n u hu).symm) h5
  have h7 : ∀ v ∈ Icc 0 b, B.run v = B.run 0 := fun v hv => by
    have hu : v / b ∈ I := ⟨div_nonneg hv.1 hb0.le, (div_le_one hb0).2 hv.2⟩
    have h8 := h4 _ hu
    rw [hc, N17_1Fin.part_run B hb hu, N17_1Fin.part_run B hb mem0, mul_zero, mul_div_cancel₀ _ hb0.ne'] at h8
    exact h8
  exact hB (N47_2Fin.no_rest B mem0 hb hb0 h7 1 mem1).symm

section
variable {A : Curve} (h0 : A.start = pole) (h1 : A.finish = pt 0) (h2 : pt 0 ∉ A.openTrace) (h3 : ContinuousOn coneProjection A.trace)
include h0 h1 h2 h3

omit h3 in
/-- The projection of the lifted path rests on no interval. -/
theorem moves {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ c ∈ Icc a b, coneProjection (A.run c) ≠ coneProjection (A.run a) := by
  by_contra hn
  push Not at hn
  set b' := (a + b) / 2 with hb'
  have l1 : a < b' := by rw [hb']; linarith
  have l2 : b' < b := by rw [hb']; linarith
  set a' := (a + b') / 2 with ha'
  have l3 : a < a' := by rw [ha']; linarith
  have l4 : a' < b' := by rw [ha']; linarith
  have hoff : ∀ s ∈ Icc a' b', A.run s ≠ pt 0 := fun s hs e => h2 ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, e⟩
  have hsame : ∀ s ∈ Icc a' b', coverDisk 1 (A.run s) = coverDisk 1 (A.run a') := fun s hs => by
    rw [← N72_3Fin.cone_eq, hn s ⟨by linarith [hs.1], by linarith [hs.2]⟩, hn a' ⟨l3.le, by linarith⟩]
  have hc : ContinuousOn (fun s => ‖wc (A.run s) - wc (A.run a')‖) (Icc a' b') := by
    refine ContinuousOn.norm (ContinuousOn.sub (fun s hs => ?_) continuousOn_const)
    exact ((N59_2Fin.continuousAt_wc (hoff s hs)).comp (N17_2Window.continuous_run A).continuousAt).continuousWithinAt
  have hconst : ∀ s ∈ Icc a' b', A.run s = A.run a' := fun s hs => by
    by_contra hne
    have h5 : 2 ≤ ‖wc (A.run s) - wc (A.run a')‖ := not_lt.1 fun h6 =>
      hne (N64_8Fin.cover_near (hoff s hs) (hoff a' ⟨le_rfl, l4.le⟩) h6 (hsame s hs))
    have h6 := intermediate_value_Icc hs.1 (hc.mono (Icc_subset_Icc le_rfl hs.2))
    obtain ⟨v, hv, e⟩ := h6 (show (1 : ℝ) ∈ _ from ⟨by simp, by linarith⟩)
    have hv' : v ∈ Icc a' b' := ⟨hv.1, hv.2.trans hs.2⟩
    have e' : ‖wc (A.run v) - wc (A.run a')‖ = 1 := e
    have h7 := N64_8Fin.cover_near (hoff v hv') (hoff a' ⟨le_rfl, l4.le⟩) (by rw [e']; norm_num) (hsame v hv')
    rw [h7, sub_self, norm_zero] at e'
    exact zero_ne_one e'
  have h8 := N47_2Fin.no_rest A (a := a') (b := b') ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ l4 hconst 1 mem1
  have h9 : A.finish = A.start := h8
  rw [h0, h1] at h9
  exact OnePoint.coe_ne_infty _ h9

/-- **Beginnings of the lifted path with the same projection are equal.** -/
theorem cuts_inj {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : (A.part 0 t).map coneProjection = (A.part 0 t').map coneProjection) : t = t' := by
  have hG : ContinuousOn (fun s => coneProjection (A.run s)) (Icc 0 1) := h3.comp (N17_2Window.continuous_run A).continuousOn fun s hs => run_mem A hs
  obtain ⟨κ, hκ⟩ := exists_clocked hG
  have hs := hκ.strict fun a b ha hab hb => moves h0 h1 h2 ha hab hb
  set B := Curve.ofFun fun s => coneProjection (A.run s) with hBdef
  have key : ∀ v ∈ Ioo (0 : ℝ) 1, (A.part 0 v).map coneProjection = B.part 0 (κ v) := fun v hv => by
    have hsub : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hv.2.le
    have e := N47_2Fin.part_of (d := B) hv.1.le (hκ.cont.mono hsub) (hκ.mono.mono hsub) fun u hu => hκ.run u (hsub hu)
    rw [hκ.toClk.zero] at e
    rw [e, N60_4Fin.part_map le_rfl hv.1.le hv.2.le h3]
  have hne : B.start ≠ B.finish := by
    have e0 : B.start = coneProjection pole := by
      show B.run 0 = _
      rw [← hκ.toClk.zero, hκ.run 0 mem0]; exact congrArg _ h0
    have e1 : B.finish = pt 0 := by
      show B.run 1 = _
      rw [← hκ.one, hκ.run 1 mem1, show A.run 1 = pt 0 from h1, N72_3Fin.cone_eq]; exact N57_2Fin.cov_zero 1
    rw [e0, e1]
    rw [N72_3Fin.cone_eq]; exact N57_2Fin.cov_ne 1 (OnePoint.infty_ne_coe _)
  rw [key t ht, key t' ht'] at h
  have m : ∀ v ∈ Ioo (0 : ℝ) 1, 0 < κ v ∧ κ v ∈ I := fun v hv => by
    have := hs mem0 ⟨hv.1.le, hv.2.le⟩ hv.1
    rw [hκ.toClk.zero] at this
    exact ⟨this, hκ.maps ⟨hv.1.le, hv.2.le⟩⟩
  refine hs.injOn ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ ?_
  rcases le_total (κ t) (κ t') with hl | hl
  · exact pre_inj hne (m t ht).1.le hl (m t' ht').2 (m t' ht').1 h
  · exact (pre_inj hne (m t' ht').1.le hl (m t ht).2 (m t ht).1 h.symm).symm

end

variable {p : ConeProfile} {x : DiskPair}

/-- What the shape says about the lift. -/
theorem lift_facts (h : shape p x (banks p x)) : (p.lift x).start = pole ∧ (p.lift x).finish = pt 0 ∧ pt 0 ∉ (p.lift x).openTrace ∧
    ContinuousOn coneProjection (p.lift x).trace := by
  obtain ⟨⟨-, a, -, b, c, -⟩, d, -⟩ := h
  refine ⟨a, d, b, ?_⟩
  exact N17_2Rev.continuous_dilation_neg_one.comp_continuousOn c

/-- **At most one disk contains the collision.** -/
theorem joins_unique (h : shape p x (banks p x)) {C D : Chamber} (hC : joinsAt p x C) (hD : joinsAt p x D) : C = D := by
  obtain ⟨a, b, c, d⟩ := lift_facts h
  obtain ⟨C1, t, ht, et⟩ := hC
  obtain ⟨D1, s, hs, es⟩ := hD
  have m : ∀ (E : Chamber) {v : ℝ}, v ∈ E.inside (p.lift x) → v ∈ Ioo (0 : ℝ) 1 := fun E v hv =>
    ⟨(ft_mem _ _).1.trans_lt hv.1, hv.2.trans_le (ft_mem _ _).2⟩
  have e := cuts_inj a b c d (m C ht) (m D hs) (et.trans es.symm)
  subst e
  by_contra hne
  rcases h.2.2.1.1.2.2.2.2.2.1.2.1 C C1 D D1 hne with h1 | h1
  · exact absurd (ht.2.trans_le h1) (not_lt.2 hs.1.le)
  · exact absurd (hs.2.trans_le h1) (not_lt.2 ht.1.le)

/-- **The current disk of a record contains the collision.** -/
theorem joins_record {d : ConeCollision} (h : d.record p x) : joinsAt p x d.disk := by
  obtain ⟨a, b, ⟨t, ht, -, e, -⟩, f, -⟩ := h.1
  refine ⟨b, t, ht, ?_⟩
  have hc : d.cut = collisionTime p x := by
    show d.cut = (N72_3Fin.fusionTime p x.1).toNNReal
    rw [← a]; rfl
  show ((p.lift x).part 0 t).map coneProjection = _
  rw [e, f, hc]

/-! ### The reflection -/

theorem cone_mir (z : Sph) : coneProjection (mirror z) = cj (coneProjection z) := by
  show dilation (-1) (coverDisk Complex.I (mirror z)) = cj (dilation (-1) (coverDisk Complex.I z))
  rw [N72_3Fin.cov_M, N72_3Fin.cj_dil]

theorem arc_mir (hw : Whole x.1) (t : ℝ≥0) : (reverseDriver p x.1).arc t = (x.1.arc t).map cj := by
  rw [N47_2Fin.arc_def x.1, N62_7Fin.map_ofFun (hw.cont_arc t) (cj.continuous.comp_continuousOn (hw.cont_arc t)), N47_2Fin.arc_def]
  refine N1_2.ofFun_congr fun u hu => ?_
  show pt _ = cj (pt _)
  rw [cj_pt]
  exact congrArg pt (N66_2Fin.tip_neg hw.cont (hw.valid.2 _ (by rw [hw.life]; exact ENNReal.coe_lt_top)))

/-- **The reflection keeps the joining disk.** -/
theorem joins_mirror {q : ConeProfile} {g : DiskField} (hw : Whole x.1) (h : shape p x (banks p x))
    (hT : collisionTime q (reverseDriver p x.1, g) = collisionTime p x) (hl : q.lift (reverseDriver p x.1, g) = (p.lift x).map mirror)
    (hB : ∀ s, banks q (reverseDriver p x.1, g) s = (banks p x s.opp).map mirror) {D : Chamber} (hD : joinsAt q (reverseDriver p x.1, g) D) :
    ∃ C, joinsAt p x C := by
  have hB' : banks q (reverseDriver p x.1, g) = flipB (banks p x) := funext hB
  obtain ⟨-, -, -, h3⟩ := lift_facts h
  obtain ⟨hD1, t', ht', et⟩ := hD
  have hord := h.2.2.1.1
  have hd := (N72_3Fin.flip_ordered hord fun C hC hp => N17_2Comp.pole_not_mem_half (h.2.2.1.2.2.2 C hC hp)).2.2.1
  rw [hB', hd] at hD1
  obtain ⟨C, hC, rfl⟩ := hD1
  obtain ⟨τ, hτ⟩ := N47_2Fin.exists_seen (c := p.lift x) (Φ := mirror) N3_2.continuous_mirror.continuousOn N72_3Fin.M_inj.injOn
  rw [hl] at ht' et
  have h4 := (hord.2.2.2.2.2.1.1 C hC).2
  have e1 : (C.image mirror).first ((p.lift x).map mirror) = τ (C.first (p.lift x)) := hτ.first h4.1
  have e2 : (C.image mirror).last ((p.lift x).map mirror) = τ (C.last (p.lift x)) := hτ.first h4.2.1
  have ht2 : t' ∈ Ioo (τ (C.first (p.lift x))) (τ (C.last (p.lift x))) := by rw [← e1, ← e2]; exact ht'
  have hle : C.first (p.lift x) ≤ C.last (p.lift x) := by
    by_contra hn
    exact absurd (ht2.1.trans ht2.2) (not_lt.2 (hτ.mono.monotoneOn (ft_mem _ _) (ft_mem _ _) (not_le.1 hn).le))
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hle hτ.cont.continuousOn ⟨ht2.1.le, ht2.2.le⟩
  have htI : t ∈ I := ⟨(ft_mem _ _).1.trans ht.1, ht.2.trans (ft_mem _ _).2⟩
  refine ⟨C, hC, t, ⟨ht.1.lt_of_ne fun e => ht2.1.ne (by rw [e]), ht.2.lt_of_ne fun e => ht2.2.ne (by rw [e])⟩, ?_⟩
  have hsub : Icc 0 t ⊆ I := Icc_subset_Icc le_rfl htI.2
  have e3 : ((p.lift x).map mirror).part 0 (τ t) = ((p.lift x).part 0 t).map mirror := by
    have e := N47_2Fin.part_of (d := (p.lift x).map mirror) (σ := τ) htI.1 hτ.cont.continuousOn (hτ.mono.monotoneOn.mono hsub) fun u hu => hτ.run u (hsub hu)
    rw [hτ.zero] at e
    rw [e, N60_4Fin.part_map le_rfl htI.1 htI.2 N3_2.continuous_mirror.continuousOn]
  have hsubt : ((p.lift x).part 0 t).trace ⊆ (p.lift x).trace := by
    rw [N15_1.trace_part _ le_rfl htI.1 htI.2]; exact image_mono hsub
  have e4 : (((p.lift x).part 0 t).map coneProjection).map cj = (x.1.arc (collisionTime p x)).map cj := by
    rw [N60_4Fin.map_comp (h3.mono hsubt) cj.continuous.continuousOn]
    rw [show (cj ∘ coneProjection : SphereMap) = coneProjection ∘ mirror from funext fun z => (cone_mir z).symm]
    have hc2 : ContinuousOn coneProjection (mirror '' ((p.lift x).part 0 t).trace) := by
      rintro _ ⟨z, hz, rfl⟩
      have k0 : ContinuousWithinAt coneProjection ((p.lift x).part 0 t).trace (mirror (mirror z)) := by rw [N72_3Fin.M_M]; exact (h3.mono hsubt) z hz
      have k1 : ContinuousWithinAt (coneProjection ∘ mirror) (mirror '' ((p.lift x).part 0 t).trace) (mirror z) :=
        k0.comp N3_2.continuous_mirror.continuousWithinAt (by rintro _ ⟨w, hw', rfl⟩; rw [N72_3Fin.M_M]; exact hw')
      replace k1 := cj.continuous.continuousAt.comp_continuousWithinAt k1
      refine k1.congr (fun w _ => ?_) ?_ <;> (show _ = cj (coneProjection (mirror _)); rw [← cone_mir, N72_3Fin.M_M])
    rw [← N60_4Fin.map_comp N3_2.continuous_mirror.continuousOn hc2, ← e3, et, hT, arc_mir hw]
  have e5 := congrArg (fun B : Curve => B.map cj) e4
  have hcc : ∀ B : Curve, (B.map cj).map cj = B := fun B => by
    rw [N60_4Fin.map_comp cj.continuous.continuousOn cj.continuous.continuousOn]
    exact N60_4Fin.map_self fun z _ => N72_3Fin.cj_cj z
  simpa only [hcc] using e5

end IGBlueprint.Lib.N72_6Fin
