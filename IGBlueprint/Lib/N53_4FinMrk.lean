import IGBlueprint.Lib.N53_4FinLnk
import IGBlueprint.Lib.N53_4FinVwD

/-!
# Node 53.4: step 4: the separator exists

`Fld.links`: the link of the clocks for the traversal `strp`. `Fld.dense`: the visits to the labels are dense in the physical time.
`markStep`: step 4 of the node.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (time_phys phys_time points_dom)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {h : WPField p.r} {d : InwardLift} {Y : Curve} {θ : ℝ → ℝ}

theorem Fld.links (hK : narrow K) (H : Fld K G p z h) : ∃ θ, Lnk (strp K p h) ((lowVisits K G p z).path h) θ := by
  obtain ⟨T, φ, S, R⟩ := H.str hK
  obtain ⟨θ, hθ⟩ := H.link R (Run'.run_valid R.run R.own)
  obtain ⟨ψ, hψ⟩ := R.clk
  refine ⟨ψ ∘ θ, ψ.monotone.comp_monotoneOn hθ.mono, fun t _ => ?_, fun u hu => ?_⟩
  · obtain ⟨u, hu, e⟩ := hθ.surj (mem_univ (ψ.symm t))
    exact ⟨u, hu, by rw [Function.comp_apply, e, ψ.apply_symm_apply]⟩
  · rw [hθ.dom u hu]; congr 1
    exact (dom_shift (d := strp K p h) (e := prj S) ψ hψ (fun _ => rfl) (fun _ => rfl) _).symm

theorem dom_inj (hd : d.valid) {a b : ℝ} (h : d.dom a = d.dom b) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd (hd.2.2.2.2.2.1 a b h1) (by rw [h]; exact ssubset_irrefl _)
  · exact h1
  · exact absurd (hd.2.2.2.2.2.1 b a h1) (by rw [h]; exact ssubset_irrefl _)

/-- The time of a visit is inside. -/
theorem Fld.time_in (hz : Labels z) (H : Fld K G p z h) {i : ℕ} (hi : h ∈ (lowVisits K G p z).visited i) :
    (lowVisits K G p z).time h i ∈ Ioo (0:ℝ) 1 ∧ ((lowVisits K G p z).path h).run ((lowVisits K G p z).time h i) = pt (z i) := by
  have hf := H.flow
  have hi : pt (z i) ∈ ((lowVisits K G p z).path h).trace := hi
  obtain ⟨t, ht, e⟩ := hi
  have hb : BddBelow (insert 1 {t ∈ unitInterval | ((lowVisits K G p z).path h).run t ∈ ({pt (z i)} : Set Sph)}) :=
    ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩
  have h1 : (lowVisits K G p z).time h i ∈ Icc (0:ℝ) 1 := ⟨le_csInf ⟨1, .inl rfl⟩ (by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]), csInf_le hb (.inl rfl)⟩
  have h2 : ((lowVisits K G p z).path h).run ((lowVisits K G p z).time h i) = pt (z i) :=
    N19_3Fin.run_first (F := {pt (z i)}) isClosed_singleton ht e
  refine ⟨⟨lt_of_le_of_ne h1.1 fun e => ?_, lt_of_le_of_ne h1.2 fun e => ?_⟩, h2⟩
  · rw [← e, hf.start] at h2; exact OnePoint.coe_ne_infty _ h2.symm
  · rw [e, hf.finish] at h2; exact hz.2 i (OnePoint.coe_injective h2).symm

theorem target_dom (hθ : Lnk d ((lowVisits K G p z).path h) θ) {i : ℕ} (hi : (lowVisits K G p z).time h i ∈ Ioo (0:ℝ) 1) :
    (lowVisits K G p z).target h i = win (d.dom (θ ((lowVisits K G p z).time h i))) := by
  have h1 : pt ⁻¹' zeroComponent ((lowVisits K G p z).past h i).trace = d.dom (θ ((lowVisits K G p z).time h i)) := by
    show pt ⁻¹' zeroComponent (((lowVisits K G p z).path h).part 0 ((lowVisits K G p z).time h i)).trace = _
    rw [hθ.dom _ hi]; exact preimage_image_eq _ OnePoint.coe_injective
  show win _ = _
  rw [h1]

/-- **The visits are dense.** -/
theorem Fld.dense (hz : Labels z) (H : Fld K G p z h) (hθ : Lnk d ((lowVisits K G p z).path h) θ) {a b : ℝ} (hab : a < b) :
    ∃ i, h ∈ (lowVisits K G p z).visited i ∧ θ ((lowVisits K G p z).time h i) ∈ Ioo a b := by
  obtain ⟨a', h1, h2⟩ := exists_between hab
  obtain ⟨b', h3, h4⟩ := exists_between h2
  obtain ⟨u, hu, eu⟩ := hθ.surj (mem_univ a')
  obtain ⟨v, hv, ev⟩ := hθ.surj (mem_univ b')
  have huv : u < v := by
    by_contra hc
    have := hθ.mono hv hu (not_lt.1 hc)
    rw [eu, ev] at this; exact absurd h3 (not_lt.2 this)
  obtain ⟨-, -, -, -, -, f1, -, f2⟩ := H.fill
  obtain ⟨_, hw, i, rfl⟩ := hz.1.inter_open_nonempty _ isOpen_interior (f2 u v hu.1.le huv hv.2.le)
  have hsub : (((lowVisits K G p z).path h).part u v).finiteTrace ⊆ ((lowVisits K G p z).path h).finiteTrace := by
    refine preimage_mono ?_
    rw [N15_1.trace_part _ hu.1.le huv.le hv.2.le]
    exact image_mono (Icc_subset_Icc hu.1.le hv.2.le)
  have hi : h ∈ (lowVisits K G p z).visited i := hsub (interior_subset hw)
  have hw' : pt (z i) ∈ (((lowVisits K G p z).path h).part u v).trace := by
    have h5 : z i ∈ (((lowVisits K G p z).path h).part u v).finiteTrace := interior_subset hw
    exact h5
  rw [N15_1.trace_part _ hu.1.le huv.le hv.2.le] at hw'
  obtain ⟨r, hr, er⟩ := hw'
  have ht := H.time_in hz hi
  have e : (lowVisits K G p z).time h i = r := by
    obtain ⟨t, -, ht'⟩ := f1 i (interior_mono hsub hw)
    exact (ht' _ ⟨Ioo_subset_Icc_self ht.1, ht.2⟩).trans (ht' r ⟨⟨hu.1.le.trans hr.1, hr.2.trans hv.2.le⟩, er⟩).symm
  have hrI : r ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans_le hr.1, hr.2.trans_lt hv.2⟩
  refine ⟨i, hi, ?_⟩
  rw [e]
  exact ⟨h1.trans_le (eu ▸ hθ.mono hu hrI hr.1), (hθ.mono hrI hv hr.2).trans_lt (ev ▸ h4)⟩

/-- The capacity time of the disk view is the time of the visit. -/
theorem view_time (hd : d.valid) (hc : d.clock) (hθ : Lnk d ((lowVisits K G p z).path h) θ) {i : ℕ}
    (hi : (lowVisits K G p z).time h i ∈ Ioo (0:ℝ) 1) {s : ℝ} (hs : win (d.regionAt s) = (lowVisits K G p z).target h i) :
    s = d.time (θ ((lowVisits K G p z).time h i)) := by
  rw [target_dom hθ hi] at hs
  have h1 := congrArg points hs
  rw [N45_1Fin.points_region hd, points_dom hd] at h1
  rw [← dom_inj hd h1, time_phys hc]

/-- **Step 4.** -/
theorem markStep : MarkStep := by
  intro K G p z h hK hp hz H hd w hw
  obtain ⟨θ, hθ⟩ := H.links hK
  have hc := hw.1
  have key : ∀ i, h ∈ (lowVisits K G p z).visited i →
      (Bornology.IsBounded ((strp K p h).dom (θ ((lowVisits K G p z).time h i))) ↔ p.r < 2 * lam p.q) ∧
      (p.r < 2 * lam p.q → ∃ v, (strp K p h).test ((strp K p h).time (θ ((lowVisits K G p z).time h i))) (w ((strp K p h).time (θ ((lowVisits K G p z).time h i)))) v) := by
    intro i hi
    have ht := (H.time_in hz hi).1
    obtain ⟨o, h1, h2⟩ := H.view i hi
    obtain ⟨g1, -, g3, -⟩ := viewStep K G p z h hK hp hz H hd w hw i hi o h1 h2
    have e := view_time hd hc hθ ht g1
    rw [e] at g3
    refine ⟨?_, fun hr => ⟨_, g3 hr⟩⟩
    obtain ⟨-, hat⟩ := H.cone
    obtain ⟨-, -, -, hv⟩ := hat ((lowVisits K G p z).pin h i)
    obtain ⟨hv, -, hdom, -⟩ := hv i hi
    have hbd := hv.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hdom, target_dom hθ ht, points_dom hd] at hbd
    exact hbd
  rcases le_or_gt (2 * lam p.q) p.r with hr | hr
  · refine .inl fun s hb => ?_
    obtain ⟨i, hi, h1⟩ := H.dense hz hθ (lt_add_one ((strp K p h).phys s))
    exact absurd ((key i hi).1.1 (hb.subset (N45_1Fin.dom_anti hd h1.1.le))) (not_lt.2 hr)
  · refine .inr ⟨fun s => ?_, fun s => ?_⟩
    · obtain ⟨i, hi, h1⟩ := H.dense hz hθ (sub_one_lt ((strp K p h).phys s))
      exact ((key i hi).1.2 hr).subset (N45_1Fin.dom_anti hd h1.2.le)
    · rw [mem_closure_iff_nhds]
      intro N hN
      obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 hN
      obtain ⟨i, hi, h1⟩ := H.dense hz hθ (N45_1Fin.phys_mono hc (show s < s + ε by linarith))
      refine ⟨_, hB ?_, (key i hi).2 hr⟩
      have h2 := hc.1 h1.1
      have h3 := hc.1 h1.2
      rw [time_phys hc] at h2 h3
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

end IGBlueprint.Lib.N53_4Fin
