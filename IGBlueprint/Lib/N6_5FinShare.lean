import IGBlueprint.Lib.N6_5FinDis

/-!
# Node 6.5: pockets of two holders with a common part

* `share`: a common part of two simple curves, on the two clocks;
* `same_region`: pockets of two holders with the same arc on the same side have the same disk;
* `arm_transfer`: the law of the path of such a pocket is the same for the two holders.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)
open N3_2 (heightOf)

local notation "I" => unitInterval

theorem par_ofRaw {p : RawCurve} (hp : Function.Injective p) :
    ∃ φ, Par (Curve.ofRaw p) (fun t => p (projIcc 0 1 zero_le_one t)) φ := by
  have hL := N4_5B.clock_pos hp
  refine ⟨fun t => N4_3Rep.Phi p (projIcc 0 1 zero_le_one t), N4_5B.simple_ofRaw hp,
    fun t _ => (N4_3Rep.Phi p _).2, fun t _ => N4_5B.run_Phi hp _, fun s hs t ht hst => ?_,
    fun u hu => ?_⟩
  · show (N4_3Rep.Phi p (projIcc 0 1 zero_le_one s) : ℝ) < N4_3Rep.Phi p (projIcc 0 1 zero_le_one t)
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht]
    refine lt_of_le_of_ne (N4_3Rep.Phi_mono p (show (⟨s, hs⟩ : I) ≤ ⟨t, ht⟩ from hst.le)) fun he => ?_
    exact hst.ne (congrArg Subtype.val (N4_5B.Phi_inj hp (Subtype.ext he)))
  · obtain ⟨t, ht⟩ := N4_3Rep.Phi_surj p hL ⟨u, hu⟩
    refine ⟨t, t.2, ?_⟩
    show (N4_3Rep.Phi p (projIcc 0 1 zero_le_one (t : ℝ)) : ℝ) = u
    rw [projIcc_val, ht]

theorem par_part {c : Curve} (hc : c.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ φ, Par (c.part u v) (fun t => c.run (u + (v - u) * t)) φ := by
  obtain ⟨φ, h⟩ := par_ofRaw (N4_5B.partP_inj hc hu huv hv)
  rw [← N4_5B.part_eq] at h
  refine ⟨φ, h.simple, h.mem, fun t ht => (h.run t ht).trans ?_, h.mono, h.surj⟩
  simp only [projIcc_of_mem _ ht]
  rfl

/-- The clocks of a common part of two curves. -/
structure Share (C D : Curve) (s t s' t' : ℝ) (θ : ℝ → ℝ) : Prop where
  left : θ s = s'
  right : θ t = t'
  mono : StrictMonoOn θ (Icc s t)
  mem : ∀ u ∈ Icc s t, θ u ∈ Icc s' t'
  run : ∀ u ∈ Icc s t, D.run (θ u) = C.run u
  surj : ∀ v ∈ Icc s' t', ∃ u ∈ Icc s t, θ u = v

/-- **A common part of two simple curves.** -/
theorem share {C D : Curve} (hC : C.Simple) (hD : D.Simple) {s t s' t' : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ 1) (hs' : 0 ≤ s') (hst' : s' < t') (ht' : t' ≤ 1)
    (h : C.part s t = D.part s' t') : ∃ θ, Share C D s t s' t' θ := by
  obtain ⟨φ, hφ⟩ := par_part hC hs hst ht
  obtain ⟨ψ, hψ⟩ := par_part hD hs' hst' ht'
  rw [← h] at hψ
  have hex : ∀ v : ℝ, ∃ v', v ∈ I → v' ∈ I ∧ ψ v' = φ v := fun v => by
    by_cases hv : v ∈ I
    · obtain ⟨v', h1, h2⟩ := hψ.surj _ (hφ.mem v hv)
      exact ⟨v', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose χ hχ using hex
  have hd := sub_pos.2 hst
  have hd' := sub_pos.2 hst'
  have loc : ∀ u ∈ Icc s t, (u - s) / (t - s) ∈ I := fun u hu =>
    ⟨div_nonneg (sub_nonneg.2 hu.1) hd.le, (div_le_one hd).2 (sub_le_sub_right hu.2 _)⟩
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have χ0 : χ 0 = 0 := hψ.mono.injOn (hχ 0 h0I).1 h0I (by rw [(hχ 0 h0I).2, hφ.zero, hψ.zero])
  have χ1 : χ 1 = 1 := hψ.mono.injOn (hχ 1 h1I).1 h1I (by rw [(hχ 1 h1I).2, hφ.one, hψ.one])
  refine ⟨fun u => s' + (t' - s') * χ ((u - s) / (t - s)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [χ0]
  · simp [div_self hd.ne', χ1]
  · intro u hu v hv huv
    have h1 : (u - s) / (t - s) < (v - s) / (t - s) :=
      div_lt_div_of_pos_right (sub_lt_sub_right huv _) hd
    have h2 := hφ.mono (loc u hu) (loc v hv) h1
    rw [← (hχ _ (loc u hu)).2, ← (hχ _ (loc v hv)).2,
      hψ.mono.lt_iff_lt (hχ _ (loc u hu)).1 (hχ _ (loc v hv)).1] at h2
    have := mul_lt_mul_of_pos_left h2 hd'
    show s' + _ < s' + _
    linarith
  · intro u hu
    have h1 := (hχ _ (loc u hu)).1
    have h2 := mul_nonneg hd'.le h1.1
    have h3 := mul_le_mul_of_nonneg_left h1.2 hd'.le
    exact ⟨by simpa using h2, by show s' + _ ≤ t'; linarith⟩
  · intro u hu
    have h1 := hψ.run _ (hχ _ (loc u hu)).1
    have h2 := hφ.run _ (loc u hu)
    rw [(hχ _ (loc u hu)).2, h2] at h1
    show D.run (s' + (t' - s') * χ ((u - s) / (t - s))) = C.run u
    rw [← h1]
    show C.run (s + (t - s) * ((u - s) / (t - s))) = C.run u
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · intro v hv
    have hvI : (v - s') / (t' - s') ∈ I :=
      ⟨div_nonneg (sub_nonneg.2 hv.1) hd'.le, (div_le_one hd').2 (sub_le_sub_right hv.2 _)⟩
    obtain ⟨u, hu, he⟩ := hφ.surj _ (hψ.mem _ hvI)
    have hm : s + (t - s) * u ∈ Icc s t := by
      have h2 := mul_nonneg hd.le hu.1
      have h3 := mul_le_mul_of_nonneg_left hu.2 hd.le
      exact ⟨by linarith, by linarith⟩
    refine ⟨s + (t - s) * u, hm, ?_⟩
    have e : (s + (t - s) * u - s) / (t - s) = u := by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
    show s' + (t' - s') * χ ((s + (t - s) * u - s) / (t - s)) = v
    rw [e, hψ.mono.injOn (hχ u hu).1 hvI ((hχ u hu).2.trans he),
      mul_div_cancel₀ _ hd'.ne', add_sub_cancel]

/-- Sub-parts of a common part agree. -/
theorem Share.part {C D : Curve} (hC : C.Simple) (hD : D.Simple) {s t s' t' : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ 1) (hs' : 0 ≤ s') (ht' : t' ≤ 1) {θ : ℝ → ℝ} (h : Share C D s t s' t' θ) {u v : ℝ}
    (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) (huv : u < v) : C.part u v = D.part (θ u) (θ v) := by
  refine part_ext hC hD (hs.trans hu.1) huv (hv.2.trans ht) (hs'.trans (h.mem u hu).1)
    (h.mono hu hv huv) ((h.mem v hv).2.trans ht') ?_ (h.run u hu).symm (h.run v hv).symm
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ∈ Icc s t := ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
    exact ⟨θ r, ⟨h.mono.monotoneOn hu hr' hr.1, h.mono.monotoneOn hr' hv hr.2⟩, h.run r hr'⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.surj r ⟨(h.mem u hu).1.trans hr.1, hr.2.trans (h.mem v hv).2⟩
    exact ⟨q, ⟨(h.mono.le_iff_le hu hq).1 hr.1, (h.mono.le_iff_le hq hv).1 hr.2⟩, (h.run q hq).symm⟩

variable {τ : Side} {C D : Curve} {p q : Pocket}

theorem arc_trace (hp : p.ofChord C) : (p.arc C).trace = C.run '' Icc p.first p.last :=
  N15_1.trace_part C hp.1 hp.2.1.le hp.2.2.1

theorem arc_ends (p : Pocket) (C : Curve) :
    (p.arc C).start = C.run p.first ∧ (p.arc C).finish = C.run p.last :=
  ⟨N1_1J.part_start _ _ _, N1_1J.part_finish _ _ _⟩

/-- The genuine bases of pockets with the same arc agree. -/
theorem same_base (hC : Good C) (hD : Good D) (hp : p.ofChord C) (hq : q.ofChord D)
    (hps : p.side = τ) (hqs : q.side = τ) (h : p.arc C = q.arc D) : p.base = q.base := by
  have e1 : C.run p.first = D.run q.first := by rw [← (arc_ends p C).1, ← (arc_ends q D).1, h]
  have e2 : C.run p.last = D.run q.last := by rw [← (arc_ends p C).2, ← (arc_ends q D).2, h]
  have hh : heightOf '' p.base = heightOf '' q.base := by
    rw [height_base hC hp hps, height_base hD hq hqs, e1, e2]
  have hp' := left_base hp hps
  have hq' := left_base hq hqs
  exact Subset.antisymm (fun z hz => by
      obtain ⟨z', hz', he⟩ := hh ▸ mem_image_of_mem heightOf hz
      rwa [← height_inj (hq' hz') (hp' hz) he])
    (fun z hz => by
      obtain ⟨z', hz', he⟩ := hh.symm ▸ mem_image_of_mem heightOf hz
      rwa [← height_inj (hp' hz') (hq' hz) he])

/-- **Pockets of two holders with the same arc have the same disk.** -/
theorem same_region (hC : Good C) (hD : Good D) (hp : p.ofChord C) (hq : q.ofChord D)
    (hps : p.side = τ) (hqs : q.side = τ) (h : p.arc C = q.arc D) : p.dom = q.dom := by
  have hbase := same_base hC hD hp hq hps hqs h
  have key : ∀ {E : Curve} {r : Pocket}, r.ofChord E →
      onSphere r.dom ⊆ half \ (r.arc E).trace ∧
        closure (onSphere r.dom) ∩ (half \ (r.arc E).trace) ⊆ onSphere r.dom := by
    intro E r hr
    refine ⟨fun z hz => ⟨(N6_6Region.dom_in hr hz).1, fun hn => ?_⟩, fun z hz => ?_⟩
    · rw [arc_trace hr] at hn
      refine (N6_6Region.dom_in hr hz).2 ?_
      exact image_mono (Icc_subset_Icc hr.1 hr.2.2.1) hn
    · rcases N6_6Region.closed_cases hr hz.1 with h1 | h1 | h1
      · exact h1
      · obtain ⟨t, -, rfl⟩ := hr.2.2.2.2.2.1 h1
        exact ((N4_5B.realPt_mem_frontier t).2 hz.2.1).elim
      · exact absurd ((arc_trace hr).symm ▸ h1) hz.2.2
  obtain ⟨a1, a2⟩ := key hp
  obtain ⟨b1, b2⟩ := key hq
  rw [← h] at b1 b2
  have hu : p.side.sign ∈ p.side.ray := by
    show 0 < p.side.sign * p.side.sign
    rw [N6_6.sign_mul_self]; exact one_pos
  have hxb := base_coord hp hu
  have hxb' : realPt (p.atReal p.side.sign) ∈ q.base := hbase ▸ hxb
  have hx : realPt (p.atReal p.side.sign) ∉ (p.arc C).trace := fun hn => by
    rw [arc_trace hp] at hn
    exact disjoint_left.1 hp.2.2.2.2.2.2.1 hxb (image_mono (Icc_subset_Icc hp.1 hp.2.2.1) hn)
  have := N6_6Region.region_at (N6_6Region.dom_region hp) (N6_6Region.dom_region hq) a1 b1 a2 b2 hx
    (N6_6Region.base_closure hp hxb) (N6_6Region.base_closure hq hxb')
  exact SetLike.coe_injective (OnePoint.coe_injective.image_injective this)

/-- A pocket read on the clock of another holder with the same arc. -/
theorem move_pocket (hC : Good C) (hD : Good D) (hp : p.ofChord C) (hq : q.ofChord D)
    (hps : p.side = τ) (hqs : q.side = τ) (h : p.arc C = q.arc D) :
    ({p with first := q.first, last := q.last} : Pocket).ofChord D := by
  have hdom := same_region hC hD hp hq hps hqs h
  have hbase := same_base hC hD hp hq hps hqs h
  have e1 : C.run p.first = D.run q.first := by rw [← (arc_ends p C).1, ← (arc_ends q D).1, h]
  have e2 : C.run p.last = D.run q.last := by rw [← (arc_ends p C).2, ← (arc_ends q D).2, h]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hq
  refine ⟨b1, b2, b3, ?_, ?_, a6, ?_, ?_, b9, a10⟩
  · show IsComp (H \ D.finiteTrace) (points p.dom)
    rw [hdom]; exact b4
  · show StripChart p.chart (onSphere p.dom) (D.run q.first) (D.run q.last)
    rw [← e1, ← e2]; exact a5
  · show Disjoint p.base D.trace
    rw [hbase]; exact b7
  · show bank p.chart p.side.opp = (q.arc D).openTrace
    rw [← h]; exact a8

variable {k b : ℝ} {w : Word}

/-- **The path law of a common pocket is the same for the two holders.** -/
theorem arm_transfer (hk : 0 < k) (hw : w.legal) (hb : -2 < b) (hC : Good C) (hD : Good D)
    (i : Disks τ C) {x y : ℝ} (hx : x ∈ contacts τ D) (hy : y ∈ contacts τ D) (hxy : x < y)
    (hno : Disjoint (Ioo x y) (contacts τ D))
    (h : C.part (representative i).first (representative i).last = D.part x y) :
    ∃ j : Disks τ D, (representative j).first = x ∧ (representative j).last = y ∧
      armLaw k w b j = armLaw k w b i := by
  obtain ⟨q, hq, hqs, rfl, rfl⟩ := between_contacts hD hx hy hxy hno
  obtain ⟨hp, hps, -⟩ := rep_info i
  have hp' := move_pocket hC hD hp hq hps hqs h
  have hdom := same_region hC hD hp hq hps hqs h
  set p' : Pocket := {representative i with first := q.first, last := q.last} with hp'def
  have hps' : p'.side = τ := hps
  refine ⟨diskOf hp' hps', ?_, ?_, ?_⟩
  · exact (times_of_dom hD (rep_info (diskOf hp' hps')).1 hp' (rep_info (diskOf hp' hps')).2.2).1
  · exact (times_of_dom hD (rep_info (diskOf hp' hps')).1 hp' (rep_info (diskOf hp' hps')).2.2).2
  · exact armLaw_eq hk hw hb hD hp' hps' (armWord_spec hw hb i).2

end IGBlueprint.Lib.N6_5Fin
