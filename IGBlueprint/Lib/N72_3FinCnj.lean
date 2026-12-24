import IGBlueprint.Lib.N72_3FinFlp
import IGBlueprint.Lib.N72_3FinLft

/-!
# Node 72.3: the shape in the mirror

`cj`: complex conjugation of the sphere. The cover takes `mirror` to `cj` (`cov_M`). `shape_flip`: the mirrored band is a shape of the mirrored lift.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

/-- Complex conjugation of the sphere. -/
def cj : Sph ≃ₜ Sph := Complex.conjLIE.toHomeomorph.onePointCongr

theorem cj_pt (z : ℂ) : cj (pt z) = pt (star z) := rfl
theorem cj_cj (x : Sph) : cj (cj x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show cj (cj (pt z)) = pt z; rw [cj_pt, cj_pt, star_star]

theorem cj_dil (x : Sph) : cj (dilation (-1) x) = dilation (-1) (cj x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show cj (dilation (-1) (pt z)) = dilation (-1) (cj (pt z)); rw [dil_pt, cj_pt, cj_pt, dil_pt, star_neg]

theorem cov_M (x : Sph) : coverDisk Complex.I (mirror x) = cj (coverDisk Complex.I x) := by
  have key : ∀ v : ℂ, (cis (2 * Complex.I.arg) * Complex.exp (coverTurn (-(star v)))) = star (cis (2 * Complex.I.arg) * Complex.exp (coverTurn v)) := fun v => by
    rw [arg_I, cis_pi]
    show _ = (starRingEnd ℂ) _
    rw [map_mul, map_neg, map_one, ← Complex.exp_conj]
    unfold coverTurn
    rw [map_div₀, map_neg, Complex.conj_I]
    congr 2
    show -Complex.I / -(starRingEnd ℂ) v = _
    rw [neg_neg, neg_div_neg_eq]
  induction x using OnePoint.rec with
  | infty =>
    have h := key 0
    rw [star_zero, neg_zero] at h
    have e : coverDisk Complex.I (OnePoint.infty : Sph) = pt (cis (2 * Complex.I.arg) * Complex.exp (coverTurn 0)) := by
      unfold coverDisk; rw [ite_eq_right (show (OnePoint.infty : Sph) ≠ pt 0 from OnePoint.infty_ne_coe _)]; rfl
    show coverDisk Complex.I (OnePoint.infty : Sph) = cj (coverDisk Complex.I (OnePoint.infty : Sph))
    rw [e, cj_pt, ← h]
  | coe z =>
    show coverDisk Complex.I (mirror (pt z)) = cj (coverDisk Complex.I (pt z))
    rw [N1_1.mirror_pt]
    by_cases hz : z = 0
    · subst hz
      rw [star_zero, neg_zero]
      unfold coverDisk; rw [ite_eq_left rfl, cj_pt, star_zero]
    · have h1 : pt (-(star z)) ≠ pt 0 := fun e => hz (star_eq_zero.1 (neg_eq_zero.1 (OnePoint.coe_injective e)))
      have h2 : pt z ≠ pt 0 := fun e => hz (OnePoint.coe_injective e)
      unfold coverDisk
      rw [ite_eq_right h1, ite_eq_right h2, cj_pt]; exact congrArg pt (key z)

theorem half_M : mirror '' half = half := by
  have h : ∀ x ∈ half, mirror x ∈ half := fun x hx => (N5_4.mirror_mem_half_iff x).2 hx
  exact subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) fun x hx => ⟨mirror x, h x hx, M_M x⟩

theorem disc_cj : cj '' disc = disc := by
  have h : ∀ x ∈ disc, cj x ∈ disc := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨star z, mem_ball_zero_iff.2 (by rw [norm_star]; exact mem_ball_zero_iff.1 hz), rfl⟩
  exact subset_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) fun x hx => ⟨cj x, h x hx, cj_cj x⟩

theorem comp_homeo (h : Sph ≃ₜ Sph) {A U : Set Sph} (hU : IsComp A U) : IsComp (h '' A) (h '' U) := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨h z, mem_image_of_mem h hz, h.image_connectedComponentIn hz⟩

theorem fill_M (A : Set Sph) (hA : north (-1) ∉ A) : coverFill (mirror '' A) = mirror '' coverFill A := by
  have h1 : mirror (north (-1)) = north (-1) := by
    show mirror (pt _) = pt _
    rw [N1_1.mirror_pt]; congr 1; simp
  unfold coverFill
  have h2 := homM.image_connectedComponentIn (show north (-1) ∈ Aᶜ from hA)
  rw [show (mirror '' A)ᶜ = mirror '' Aᶜ from N60_4Fin.image_compl homM _, show mirror '' (connectedComponentIn Aᶜ (north (-1)))ᶜ = _ from (N60_4Fin.image_compl homM _).symm]
  congr 1
  refine Eq.symm (h2.trans ?_)
  show connectedComponentIn (mirror '' Aᶜ) (mirror (north (-1))) = _
  rw [h1]

theorem north_off {A : Set Sph} (h : A ⊆ closure half) : north (-1) ∉ A := fun hm => N57_2Fin.south_out (h hm)

/-- **Contacts near the start of one side are contacts near the start of the other side.** -/
theorem near_flip {c d : Curve} (hc : c.Simple) (hd : d.Simple) (h0 : c.start = d.start)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, (c.run '' Ioo 0 t ∩ (c.trace ∩ d.trace)).Nonempty) :
    ∀ t ∈ Ioo (0 : ℝ) 1, (d.run '' Ioo 0 t ∩ (c.trace ∩ d.trace)).Nonempty := by
  intro t ht
  have hK : IsClosed (d.run '' Icc t 1) := (isCompact_Icc.image (N17_2Window.continuous_run d)).isClosed
  have h1 : c.run 0 ∈ (d.run '' Icc t 1)ᶜ := by
    rintro ⟨u, hu, e⟩
    have : u = 0 := hd ⟨ht.1.le.trans hu.1, hu.2⟩ mem0 (e.trans h0)
    linarith [hu.1, ht.1]
  have h2 := (N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds h1)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
  have hm : min δ (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, h4, h5⟩ := h _ hm
  obtain ⟨u, hu, e⟩ := h5
  refine ⟨d.run u, ⟨u, ⟨hu.1.lt_of_ne fun e0 => ?_, ?_⟩, rfl⟩, by rw [e]; exact h4, ⟨u, hu, rfl⟩⟩
  · subst e0
    have : (0 : ℝ) = s := hc mem0 ⟨hs.1.le, (hs.2.trans hm.2).le⟩ (h0.trans e)
    exact hs.1.ne this
  · by_contra hn
    refine h3 (?_ : s ∈ Metric.ball 0 δ) ⟨u, ⟨not_lt.1 hn, hu.2⟩, e⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
    exact hs.2.trans_le (min_le_left _ _)

/-- **The shape in the mirror.** -/
theorem occ_flip {p q : ConeProfile} (hK : q.K = p.K) {Z : BankPair} {X : Curve} (h : occupied p Z X) : occupied q (flipB Z) (X.map mirror) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10⟩ := h
  have hoff : ∀ C ∈ Z.disks, pole ∉ C.U := fun C hC hp => by
    obtain ⟨z, -, e⟩ := h4 C hC hp
    exact OnePoint.coe_ne_infty _ e
  obtain ⟨g1, g2, g3, g4, g5⟩ := flip_ordered h1 hoff
  have hF : coverDisk Complex.I ∘ mirror = cj ∘ coverDisk Complex.I := funext cov_M
  have him : ∀ S : Set Sph, coverDisk Complex.I '' (mirror '' S) = cj '' (coverDisk Complex.I '' S) := fun S => by
    rw [← image_comp, hF, image_comp]
  have hcl : mirror '' closure half = closure half := by rw [← (close_M half).1, half_M]
  have hXc : X.trace ⊆ Z.closed := trace_closed (pre_of_ordered h1)
  have htr : (X.map mirror).trace = mirror '' X.trace := N30_2Trace.trace_map _ N3_2.continuous_mirror
  obtain ⟨τ, hτ⟩ := exists_seen (c := X) N3_2.continuous_mirror.continuousOn M_inj.injOn
  refine ⟨⟨g1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun s => ?_, fun hk => ?_⟩
  · rw [g2, h2, htr, fill_M _ (north_off (hXc.trans h3))]
  · rw [g2, ← hcl]; exact image_mono h3
  · rw [g3]; rintro _ ⟨C, hC, rfl⟩
    show mirror '' C.U ⊆ half
    rw [← half_M]; exact image_mono (h4 C hC)
  · rw [g2]
    rintro _ ⟨x, hx, rfl⟩
    have e : EqOn (coverDisk Complex.I) (cj ∘ coverDisk Complex.I ∘ mirror) (mirror '' Z.closed) := fun y _ => by
      show _ = cj (coverDisk Complex.I (mirror y)); rw [cov_M, cj_cj]
    refine ContinuousOn.congr (cj.continuous.comp_continuousOn (h5.comp N3_2.continuous_mirror.continuousOn ?_)) e _ (mem_image_of_mem _ hx)
    rintro _ ⟨y, hy, rfl⟩; rw [M_M]; exact hy
  · have e : (flipB Z).occupied = mirror '' Z.occupied := by
      show (⋃ C ∈ (flipB Z).disks, C.U) = mirror '' ⋃ C ∈ Z.disks, C.U
      rw [g3, image_iUnion₂, biUnion_image]; rfl
    rw [e]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [cov_M, cov_M] at hxy
    exact congrArg mirror (h6 hx hy (cj.injective hxy))
  · rw [g3, g5]; rintro _ ⟨C, hC, rfl⟩
    show IsComp _ (coverDisk Complex.I '' (mirror '' C.U))
    have := comp_homeo cj (h7 C hC)
    rwa [image_sdiff cj.injective, disc_cj, ← him, ← him] at this
  · rw [g4]; rintro _ ⟨z, hz, rfl⟩ hs hf
    have hzX : z ∈ X.trace := rim_trace (pre_of_ordered h1) (Or.inl hz.1)
    rw [hτ.start] at hs; rw [hτ.finish] at hf
    rw [hτ.times hzX, hτ.first hzX, h8 z hz (fun e => hs (by rw [e])) (fun e => hf (by rw [e])), image_singleton]
  · obtain ⟨a, ha, h11⟩ := h9 s.opp
    obtain ⟨σ, hσ⟩ := exists_seen (c := Z s.opp) N3_2.continuous_mirror.continuousOn M_inj.injOn
    have haI : a ∈ I := Ioo_subset_Icc_self ha
    refine ⟨σ a, ⟨by rw [← hσ.zero]; exact hσ.mono mem0 haI ha.1, by rw [← hσ.one]; exact hσ.mono haI mem1 ha.2⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hσ.surj ⟨hu.1.le, hu.2.trans (hσ.mem haI).2⟩
    show ((Z s.opp).map mirror).run (σ v) ∈ half
    rw [hσ.run v hv, ← half_M]
    refine mem_image_of_mem _ (h11 ⟨v, ⟨?_, (hσ.mono.le_iff_le hv haI).1 hu.2⟩, rfl⟩)
    rw [← hσ.zero] at hu; exact (hσ.mono.lt_iff_lt mem0 hv).1 hu.1
  · have h11 := near_flip (h1.1 .left).1 (h1.1 .right).1 ((h1.1 .left).2.1.trans (h1.1 .right).2.1.symm) (h10 (hK ▸ hk))
    obtain ⟨σ, hσ⟩ := exists_seen (c := Z .right) N3_2.continuous_mirror.continuousOn M_inj.injOn
    intro t ht
    obtain ⟨v, hv, rfl⟩ := hσ.surj (Ioo_subset_Icc_self ht)
    have hv0 : v ∈ Ioo (0 : ℝ) 1 := ⟨(hσ.mono.lt_iff_lt mem0 hv).1 (by rw [hσ.zero]; exact ht.1), (hσ.mono.lt_iff_lt hv mem1).1 (by rw [hσ.one]; exact ht.2)⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, h12⟩ := h11 v hv0
    have huI : u ∈ I := ⟨hu.1.le, hu.2.le.trans hv.2⟩
    refine ⟨_, ⟨σ u, ⟨by rw [← hσ.zero]; exact hσ.mono mem0 huI hu.1, hσ.mono huI hv hu.2⟩, hσ.run u huI⟩, ?_⟩
    rw [g4]; exact mem_image_of_mem _ h12

/-- **The lift in the mirror.** -/
theorem lift_flip {A P : Curve} (h : A.liftsFrom Complex.I (P.map (dilation (-1)))) :
    (A.map mirror).liftsFrom Complex.I ((P.map cj).map (dilation (-1))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hd : Continuous (dilation (-1)) := N17_2Rev.continuous_dilation_neg_one
  have hM := N3_2.continuous_mirror
  obtain ⟨τ, hτ⟩ := exists_seen (c := A) hM.continuousOn M_inj.injOn
  have e1 : (P.map cj).map (dilation (-1)) = (P.map (dilation (-1))).map cj := by
    rw [N73_1Fin.map_map_univ _ cj.continuous hd, N73_1Fin.map_map_univ _ hd cj.continuous]
    exact N60_4Fin.map_congr fun x _ => (cj_dil x).symm
  have hs : ((P.map (dilation (-1))).map cj).start = cj (P.map (dilation (-1))).start := (N7_4Fin.map_facts' cj.continuous.continuousOn).1
  have hF : ContinuousOn (coverDisk Complex.I) (mirror '' A.trace) := by
    have e : EqOn (coverDisk Complex.I) (cj ∘ coverDisk Complex.I ∘ mirror) (mirror '' A.trace) := fun y _ => by
      show _ = cj (coverDisk Complex.I (mirror y)); rw [cov_M, cj_cj]
    refine ContinuousOn.congr (cj.continuous.comp_continuousOn (h5.comp hM.continuousOn ?_)) e
    rintro _ ⟨y, hy, rfl⟩; rw [M_M]; exact hy
  have hcl : mirror '' closure half = closure half := by rw [← (close_M half).1, half_M]
  rw [e1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, h1]
    show cj (pt (cis _)) = pt (cis _)
    rw [cj_pt, arg_I, cis_pi]; simp
  · rw [hτ.start, h2]; rfl
  · rw [hτ.trace, ← hcl]; exact image_mono h3
  · rw [hτ.openTrace]; rintro ⟨x, hx, e⟩
    have : x = pt 0 := by rw [← M_M x, e, N1_1.mirror_pt]; simp
    exact h4 (this ▸ hx)
  · rw [hτ.trace]; exact hF
  · rw [N60_4Fin.map_comp hM.continuousOn hF, ← h6, N60_4Fin.map_comp h5 cj.continuous.continuousOn]
    exact N60_4Fin.map_congr fun x _ => cov_M x

end IGBlueprint.Lib.N72_3Fin
