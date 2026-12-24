import IGBlueprint.Lib.N65_3FinPds
import IGBlueprint.Lib.N65_3FinBiD

/-!
# Node 65.3: `BankLater`

`bank_later`: a point of a bank which is not on the lift of the past is on the image of the bank of the same colour of the later path (no hypothesis on
the other lifts of the past). `bankLater : BankLater`.

If not, a short arc of the bank `s` in the edge of one disk `C` is off the image of `Z' s`. Each of its points has a first preimage on the later path; it is on an
edge of colour `s.opp`. The disks are countable, so three of these preimages are on the edge of one disk `C'`. They come in the same order, and `disk_side`
for the pieces between the outer two gives `s.opp = s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 open_sub Whole pre_of_ordered trace_closed rim_trace across_sub across_open edge_free free_dense first_run prec_iff contact_of contact_on)
open IGBlueprint.Lib.N57_2Fin (Stp Is Ph wp lc liftC split_trace Ph_cont Ph_conf Ph_inj half_free disk_open disks_count lift_ok rim_of of_rim lc_cont wp_cont)
open IGBlueprint.Lib.N60_4Fin (move_ends across_arc)
open IGBlueprint.Lib.N23_1Fin (AllGen)

local notation "I" => unitInterval

/-- Three points in order of an uncountable set of reals which is covered by countably many sets are in one of them. -/
theorem three_in {α : Type} {A : Set ℝ} (hA : ¬ A.Countable) {J : Set α} (hJ : J.Countable) {P : ℝ → α → Prop} (h : ∀ t ∈ A, ∃ C ∈ J, P t C) :
    ∃ C ∈ J, ∃ t₁ ∈ A, ∃ t₂ ∈ A, ∃ t₃ ∈ A, t₁ < t₂ ∧ t₂ < t₃ ∧ P t₁ C ∧ P t₂ C ∧ P t₃ C := by
  have h1 : ∃ C ∈ J, ¬ {t ∈ A | P t C}.Countable := by
    by_contra hn
    push Not at hn
    refine hA ((hJ.biUnion hn).mono fun t ht => ?_)
    obtain ⟨C, hC, hP⟩ := h t ht
    exact mem_biUnion hC ⟨ht, hP⟩
  obtain ⟨C, hC, hn⟩ := h1
  have hinf : {t ∈ A | P t C}.Infinite := fun hf => hn hf.countable
  obtain ⟨F, hF, hc⟩ := hinf.exists_subset_card_eq 3
  let e := F.orderEmbOfFin hc
  have he : ∀ i, e i ∈ A ∧ P (e i) C := fun i => hF (F.orderEmbOfFin_mem hc i)
  exact ⟨C, hC, e 0, (he 0).1, e 1, (he 1).1, e 2, (he 2).1, e.strictMono (by decide), e.strictMono (by decide), (he 0).2, (he 1).2, (he 2).2⟩

/-- The first preimage of a point. -/
theorem first_pre {Y : Curve} {Φ : SphereMap} (hΦ : ContinuousOn Φ Y.trace) {x : Sph} (hx : x ∈ Φ '' Y.trace) :
    ∃ p ∈ Y.trace, Φ p = x ∧ ∀ y ∈ Y.trace, Φ y = Φ p → Y.firstTime {p} ≤ Y.firstTime {y} := by
  have hF : ContinuousOn (fun t => Φ (Y.run t)) I := hΦ.comp (N17_2Window.continuous_run _).continuousOn fun t ht => run_mem _ ht
  set A : Set ℝ := I ∩ (fun t => Φ (Y.run t)) ⁻¹' {x} with hA
  have hmA : ∀ t ∈ I, Φ (Y.run t) = x → t ∈ A := fun t ht e => ⟨ht, e⟩
  have hAm : ∀ t ∈ A, t ∈ I ∧ Φ (Y.run t) = x := fun t ht => ht
  have hc : IsCompact A := isCompact_Icc.of_isClosed_subset (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  clear_value A
  obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := hx
  obtain ⟨t₀, h1, h3⟩ := hc.exists_isLeast ⟨t, hmA t ht e⟩
  obtain ⟨h1, h2⟩ := hAm t₀ h1
  refine ⟨Y.run t₀, run_mem _ h1, h2, fun y hy he => ?_⟩
  have h4 : Y.firstTime {y} ∈ A := hmA _ (N4_1.firstTime_mem _ _) (by rw [first_run hy, he]; exact h2)
  have h5 : Y.firstTime {Y.run t₀} ≤ t₀ := N4_1.firstTime_le h1 (mem_singleton _)
  exact h5.trans (h3 h4)

/-- **A bank off the past is a bank of the later path**, also at the other lifts of the past. -/
theorem bank_later {r r' : Radial} {T : ℝ≥0} {v' : ℂ} {Z Z' : BankPair} (hw : Whole r) (hA : AllGen r.W) (S : Stp r T r' v' Z') (hZ : Is Z (liftC r))
    (s : Side) {x : Sph} (hx : x ∈ (Z s).trace) (hoff : x ∉ (fun t => wp (lc r t)) '' Icc 0 T) : x ∈ Ph r.W T '' (Z' s).trace := by
  by_contra hbad
  have hP := pre_of_ordered hZ.ord
  have hP' := pre_of_ordered S.is.ord
  have L' := lift_ok S.whole S.gen v' S.start
  have hYc : (liftC r').trace ⊆ closure half := L'.1.2.2.1
  have hsub' : ∀ e, (Z' e).trace ⊆ (liftC r').trace := fun e => (hP'.back e).1
  have hcΦ := Ph_cont hA (T := T)
  obtain ⟨a1, -, -⟩ := split_trace hw hA S
  -- the bad set is open
  set P := (fun t => wp (lc r t)) '' Icc 0 T with hPd
  set F := P ∪ Ph r.W T '' (Z' s).trace with hFd
  have hF : IsClosed F := by
    refine IsClosed.union (isCompact_Icc.image (wp_cont.comp (lc_cont hA))).isClosed ?_
    exact ((N9_8.isClosed_trace _).isCompact.image_of_continuousOn (hcΦ.mono ((hsub' s).trans hYc))).isClosed
  have hxF : x ∉ F := fun h => h.elim hoff hbad
  obtain ⟨w, hwF, hwZ, hwc⟩ := mem_closure_iff.1 (free_dense hP hx) _ hF.isOpen_compl hxF
  obtain ⟨C, ⟨hC, t₀, ht₀, rfl⟩, -⟩ := hP.edge s w ⟨hwZ, hwc⟩
  have ha := across_arc (hP.walk s).1 hC
  set c := Z.across C s with hcd
  obtain ⟨u, v, htuv, huv⟩ := mem_nhds_iff_exists_Ioo_subset.1 (((hF.isOpen_compl.preimage (N17_2Window.continuous_run c)).inter isOpen_Ioo).mem_nhds
    ⟨hwF, ht₀⟩)
  have hcZ : ∀ t ∈ Ioo u v, c.run t ∈ (Z s).trace := fun t ht => across_sub hC (run_mem _ (Ioo_subset_Icc_self (huv ht).2))
  -- the first preimages
  have hpre : ∀ t ∈ Ioo u v, ∃ C' ∈ Z'.disks, ∃ p ∈ (Z'.across C' s.opp).openTrace, Ph r.W T p = c.run t ∧
      ∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T p → (liftC r').firstTime {p} ≤ (liftC r').firstTime {y} := fun t ht => by
    have h1 := hcZ t ht
    have h2 : c.run t ∉ F := (huv ht).1
    obtain ⟨p, hp, e, hf⟩ := first_pre (hcΦ.mono hYc) ((a1 ((hP.back s).1 h1)).resolve_left fun h => h2 (Or.inl h))
    have hrim : p ∈ Z'.rim := by
      refine (trace_closed hP' hp).resolve_left fun h => ?_
      obtain ⟨C', hC', hpC⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (img_free hw hA S hZ hC') ⟨p, hpC, rfl⟩ (e ▸ rim_of h1)
    have hns : p ∉ (Z' s).trace := fun h => h2 (Or.inr ⟨p, h, e⟩)
    have hpo : p ∈ (Z' s.opp).trace := by
      obtain ⟨e', he'⟩ := of_rim hrim
      cases s <;> cases e' <;> first | exact absurd he' hns | exact he'
    obtain ⟨C', ⟨hC', hpC⟩, -⟩ := hP'.edge s.opp p ⟨hpo, fun h => hns (contact_on s h)⟩
    exact ⟨C', hC', p, hpC, e, hf⟩
  have hunc : ¬ (Ioo u v).Countable := fun h => by
    have := h.measure_zero MeasureTheory.volume
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith [htuv.1, htuv.2]
  obtain ⟨C', hC', t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h23, ⟨p₁, hp₁, e₁, f₁⟩, ⟨p₂, hp₂, e₂, f₂⟩, p₃, hp₃, e₃, f₃⟩ := three_in hunc (disks_count hP') hpre
  have ha' := across_arc (hP'.walk s.opp).1 hC'
  set d := Z'.across C' s.opp with hdd
  have hdsub : d.trace ⊆ (Z' s.opp).trace := across_sub hC'
  -- the order
  have key : ∀ {t t' : ℝ} {ζ ζ' : ℝ}, t ∈ Ioo u v → t' ∈ Ioo u v → t < t' → ζ ∈ Ioo (0:ℝ) 1 → ζ' ∈ Ioo (0:ℝ) 1 → Ph r.W T (d.run ζ) = c.run t →
      Ph r.W T (d.run ζ') = c.run t' →
      (∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T (d.run ζ) → (liftC r').firstTime {d.run ζ} ≤ (liftC r').firstTime {y}) →
      (∀ y ∈ (liftC r').trace, Ph r.W T y = Ph r.W T (d.run ζ') → (liftC r').firstTime {d.run ζ'} ≤ (liftC r').firstTime {y}) → ζ < ζ' := by
    intro t t' ζ ζ' ht ht' hlt hζ hζ' e e' hf hf'
    by_contra hn
    have hζI := Ioo_subset_Icc_self hζ
    have hζI' := Ioo_subset_Icc_self hζ'
    have tI := Ioo_subset_Icc_self (huv ht).2
    have tI' := Ioo_subset_Icc_self (huv ht').2
    have m := hdsub (run_mem _ hζI)
    have m' := hdsub (run_mem _ hζI')
    have k1 : d.precedes (d.run ζ') (d.run ζ) := (prec_iff ha'.simple hζI' hζI).2 (not_lt.1 hn)
    have k2 := ((hP'.back s.opp).2 _ m' _ m).1 ((ha'.prec _ (run_mem _ hζI') _ (run_mem _ hζI)).1 k1)
    have k3 := first_le hw hA S (hsub' _ m) (hsub' _ m') (by rw [e]; exact fun h => (huv ht).1 (Or.inl h))
      (by rw [e']; exact fun h => (huv ht').1 (Or.inl h)) hf hf' k2.2.2
    rw [e, e'] at k3
    have k4 := ((hP.back s).2 _ (hcZ t' ht') _ (hcZ t ht)).2 ⟨(hP.back s).1 (hcZ t ht), (hP.back s).1 (hcZ t' ht'), k3⟩
    have k5 := (prec_iff ha.simple tI' tI).1 ((ha.prec _ (run_mem _ tI') _ (run_mem _ tI)).2 k4)
    linarith
  have hx₂ : Ph r.W T p₂ ∈ c.openTrace := e₂ ▸ ⟨t₂, (huv ht₂).2, rfl⟩
  have hmaps := img_disk hw hA S hZ hC hC' hp₂ hx₂
  obtain ⟨ζ₁, z₁, rfl⟩ := hp₁
  obtain ⟨ζ₂, z₂, rfl⟩ := hp₂
  obtain ⟨ζ₃, z₃, rfl⟩ := hp₃
  have o1 := key ht₁ ht₂ h12 z₁ z₂ e₁ e₂ f₁ f₂
  have o2 := key ht₂ ht₃ h23 z₂ z₃ e₂ e₃ f₂ f₃
  -- the two disks between the outer points
  obtain ⟨f, hf, hfb⟩ := hC.2.2.2
  obtain ⟨g, hg, hgb⟩ := hC'.2.2.2
  obtain ⟨f', hf', hfb'⟩ := move_ends (c := c) (s := s) (by rw [ha.start, ha.finish]; exact hf) ha.simple (hfb s) (huv ht₁).2.1 (h12.trans h23) (huv ht₃).2.2
  obtain ⟨g', hg', hgb'⟩ := move_ends (c := d) (s := s.opp) (by rw [ha'.start, ha'.finish]; exact hg) ha'.simple (hgb s.opp) z₁.1 (o1.trans o2) z₃.2
  have hCh := hZ.disk C hC
  have hCh' := S.is.disk C' hC'
  have hpH := N17_2Comp.pole_not_mem_half
  have := disk_side (Φ := Ph r.W T) (σ := s.opp) (s := s) (m := d.run ζ₂) hf' (fun h => hpH (hCh h)) hg' (fun h => hpH (hCh' h))
    (hcΦ.mono (closure_mono hCh')) hmaps
    (fun a ha b hb e => Ph_inj hA (subset_closure (hCh' ha)) (subset_closure (hCh' hb)) e fun _ => half_free hA (hCh' ha))
    (fun z hz => (Ph_conf hA (hCh' hz)).2) e₁ e₃ (by rw [hgb']; exact ⟨ζ₂, ⟨o1, o2⟩, rfl⟩) (by rw [hfb', e₂]; exact ⟨t₂, ⟨h12, h23⟩, rfl⟩)
  cases s <;> exact absurd this (by decide)

/-- **`BankLater`.** -/
theorem bankLater : BankLater := fun _ _ _ _ _ _ hw hA S hZ s _ _ ha hb hoff _ τ hτ =>
  bank_later hw hA S hZ s (run_mem _ ⟨ha.trans hτ.1.le, hτ.2.le.trans hb⟩) (hoff τ hτ)

end IGBlueprint.Lib.N65_3Fin
