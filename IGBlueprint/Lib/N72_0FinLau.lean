import IGBlueprint.Lib.N72_0FinLat
import IGBlueprint.Lib.N72_0FinOcc

/-!
# Node 72.0: the late lifted bands and the banks of the whole path

`fresh_lift`: the lifted path in the disc of the model is `Fresh`. `late_lift`: tails of the banks of the whole path are tails of the banks of each late cut; the disks
which are left early are disks of the late cuts; the disk which ends at the target becomes the last disk of a late cut, or the path has a late cut time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Lat

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen Whole run_mem mem0 mem1 first_run prec_iff)
open IGBlueprint.Lib.N57_2Fin (liftC lc wp wp_ne Kap exists_kap lift_end lc_zero Is)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin (LiftAt narrow5)
open IGBlueprint.Lib.N72_0Fin.Ban (Up part_of_lift)

variable {r : Radial} {κ : ℝ≥0 → ℝ}

theorem fresh_lift (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hU : Ban.Up r) (k : Kap r κ) :
    ∃ σ, Seen (liftC r) ((liftC r).map toModel) toModel σ ∧ Fresh 5 ((liftC r).map toModel) := by
  obtain ⟨σ, hσ⟩ := exists_seen (c := liftC r) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
  have hst0 : (liftC r).start = pole := by
    show (liftC r).run 0 = pole
    rw [← k.zero, k.run, lc_zero hA, N57_2Fin.wp_zero]
  have hsub : (liftC r).trace ⊆ closure half := N72_0Fin.Car.lift_half hw hA
  have hst : ((liftC r).map toModel).start = pt 1 := by rw [hσ.start, hst0, toModel_pole]
  have i0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨σ, hσ, ?_⟩
  · refine ⟨by rw [hst]; exact one_disc, by rw [hst]; exact one_cdisc, ?_, ?_, fun a b ha hab hb => ?_⟩
    · rw [hσ.trace, hst]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hp : x = pole
      · left; rw [hp, toModel_pole]
      · right; exact toModel_half (hsub hx) hp
    · have h1 := hσ.times (z := (liftC r).finish) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have h2 : (liftC r).times (liftC r).finish = {1} := by
        refine Subset.antisymm ?_ (by rintro _ rfl; exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩)
        rintro x ⟨hx, e⟩
        by_contra hn
        obtain ⟨t, rfl⟩ := k.surj x ⟨hx.1, lt_of_le_of_ne hx.2 hn⟩
        rw [k.run, show (liftC r).finish = pt 0 from lift_end hA hw] at e
        exact wp_ne _ e
      rw [h2, image_singleton, hσ.one] at h1
      rw [hσ.finish]; exact h1
    · have hiv := intermediate_value_Icc zero_le_one hσ.cont.continuousOn
      simp only [hσ.zero, hσ.one] at hiv
      have hm : ∀ {v v' : ℝ}, v ∈ Icc (0 : ℝ) 1 → v' ∈ Icc (0 : ℝ) 1 → v ≤ v' → σ v ≤ σ v' := fun hv hv' hvv => hσ.mono.monotoneOn hv hv' hvv
      obtain ⟨t₁, h1, e1⟩ := hiv (show a + (b - a) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      obtain ⟨t₂, h2, e2⟩ := hiv (show a + 2 * (b - a) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      have h12 : t₁ < t₂ := by
        by_contra hn
        have := hm h2 h1 (not_lt.1 hn)
        rw [e1, e2] at this; linarith
      have h21 : t₂ < 1 := lt_of_le_of_ne h2.2 fun e => by rw [e, hσ.one] at e2; linarith
      obtain ⟨u₁, rfl⟩ := k.surj t₁ ⟨h1.1, h12.trans h21⟩
      obtain ⟨u₂, rfl⟩ := k.surj t₂ ⟨h2.1, h21⟩
      obtain ⟨v, hv, X, W, hX, hW⟩ := hU u₁ u₂ (k.mono.lt_iff_lt.1 h12)
      have hvI : κ v ∈ Icc (0 : ℝ) 1 := ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, (k.lt v).le⟩
      have h3 := hm h1 hvI (k.mono hv.1).le
      have h4 := hm hvI h2 (k.mono hv.2).le
      rw [e1] at h3
      rw [e2] at h4
      refine ⟨σ (κ v), ⟨by linarith, by linarith⟩, W.projected toModel, ?_⟩
      have h5 := hσ.part i0' hvI hvI.1
      rw [hσ.zero] at h5
      rw [h5, ← part_of_lift hw hA h0 k hX]
      exact (modelStep 5 X narrow5 hX.sub hX.zero).1 W hW

/-- The disks of a band in the model. -/
theorem disks_model {X : Curve} {Z : BankPair} (hZ : Z.ordered X) (hh : ∀ C ∈ Z.disks, C.U ⊆ half) :
    (Z.projected toModel).disks = (fun C => C.image toModel) '' Z.disks := by
  refine (ordered_homeo model hZ ⟨toModel_cont.continuousOn, toModel_inj.injOn, fun C hC h => ?_, fun C hC z hz => ?_⟩).2.2
  · obtain ⟨z, -, e⟩ := hh C hC h; exact OnePoint.coe_ne_infty z e
  · have hi : (0 : ℝ) < z.im := N17_2Chart.mem_half.1 (hh C hC hz)
    have h1 : toModel (pt z) = pt (z / (z + Complex.I)) := toModel_pt (add_I_ne hi.le)
    refine ⟨by show toModel (pt z) ≠ pole; rw [h1]; exact OnePoint.coe_ne_infty _, ?_⟩
    have h2 : DifferentiableAt ℂ (fun v : ℂ => v / (v + Complex.I)) z := differentiableAt_id.div (differentiableAt_id.add_const _) (add_I_ne hi.le)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with v hv
    show value (toModel (pt v)) = _
    rw [toModel_pt (add_I_ne (le_of_lt hv))]; rfl

theorem image_inj {C D : Chamber} (h : C.image toModel = D.image toModel) : C = D := by
  obtain ⟨U, a, b⟩ := C
  obtain ⟨V, c, d⟩ := D
  simp only [Chamber.image, Chamber.mk.injEq] at h ⊢
  exact ⟨image_injective.2 toModel_inj h.1, toModel_inj h.2.1, toModel_inj h.2.2⟩

/-- **The late cuts.** -/
theorem late_lift (hw : Whole r) (hA : AllGen r.W) (h0 : r.W 0 = 0) (hU : Ban.Up r) (k : Kap r κ) {Z : BankPair} (hZ : Is Z (liftC r)) {b : ℝ}
    (hb : b ∈ Ioo (0 : ℝ) 1) (T : ℝ≥0) : ∃ t : ℝ≥0, T ≤ t ∧ ∀ v ≥ t, ∀ (Y : Curve) (W : BankPair), LiftAt r v Y → W.encloses Y →
      (∀ s, ((Z s).part b 1).suffixOf (W s)) ∧
      (∀ C ∈ Z.disks, C.leave ∈ ((Z .left).part b 1).trace → C ∈ W.disks ∧ Y.finish ∉ closure C.U) ∧
      ∀ C ∈ Z.disks, C.leave = pt 0 → ∃ E ∈ W.disks, E.enter = C.enter ∧
        (E.leave = Y.finish ∨ ∃ q ∈ Ioo T v, ∀ a < q, ∀ c ∈ Ioc q v, (liftC r).run (κ a) ≠ (liftC r).run (κ c)) := by
  obtain ⟨σ, hσ, hF⟩ := fresh_lift hw hA h0 hU k
  set X := liftC r with hX
  set X' := X.map toModel with hX'
  have hend : X.finish = pt 0 := lift_end hA hw
  have hbI := Ioo_subset_Icc_self hb
  -- the band in the model
  obtain ⟨Z₁, hZ₁⟩ := limitStep 5 _ narrow5 hF
  obtain ⟨u1, -, u3, u4⟩ := Ban.of_model (N72_0Fin.Car.lift_half hw hA) hZ₁
  have hZe : Z = Z₁.projected ofModel := Is.uniq hZ ⟨u1, u3, u4⟩
  have hZp : Z.projected toModel = Z₁ := by
    rw [hZe]; funext s
    show ((Z₁ s).map ofModel).map toModel = Z₁ s
    rw [map_comp ofModel_cont.continuousOn toModel_cont.continuousOn]
    exact map_self fun x _ => to_of x
  have hZ' : (Z.projected toModel).bandLaw 5 X' := hZp ▸ hZ₁
  have hkI : ∀ v, κ v ∈ Icc (0 : ℝ) 1 := fun v => ⟨by rw [← k.zero]; exact k.mono.monotone bot_le, (k.lt v).le⟩
  -- late times of the model
  have late : ∀ σ₀ < (1 : ℝ), ∃ t : ℝ≥0, ∀ v ≥ t, σ (κ v) ∈ Ioo σ₀ 1 := fun σ₀ h1 => by
    obtain ⟨x, hx, hxe⟩ := hσ.surj (y := max 0 ((σ₀ + 1) / 2)) ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun e => by
      rw [e, hσ.one] at hxe
      have : max 0 ((σ₀ + 1) / 2) < 1 := max_lt one_pos (by linarith)
      linarith
    obtain ⟨t, rfl⟩ := k.surj x ⟨hx.1, hx1⟩
    refine ⟨t, fun v hv => ⟨?_, ?_⟩⟩
    · have h2 := hσ.mono.monotoneOn (hkI t) (hkI v) (k.mono.monotone hv)
      rw [hxe] at h2; linarith [le_max_right 0 ((σ₀ + 1) / 2)]
    · rw [← hσ.one]; exact hσ.mono (hkI v) mem1 (k.lt v)
  -- the cut in the model
  have cut : ∀ v (Y : Curve) (W : BankPair), LiftAt r v Y → W.encloses Y → (W.projected toModel).bandLaw 5 (X'.part 0 (σ (κ v))) ∧
      X'.run (σ (κ v)) = toModel Y.finish := fun v Y W hY hW => by
    have h5 := hσ.part mem0 (hkI v) (hkI v).1
    rw [hσ.zero, ← part_of_lift hw hA h0 k hY] at h5
    refine ⟨by rw [h5]; exact (modelStep 5 Y narrow5 hY.sub hY.zero).1 W hW, ?_⟩
    rw [hσ.run _ (hkI v), part_of_lift hw hA h0 k hY, cut_finish X (hkI v)]
  have dW : ∀ {Y : Curve} {W : BankPair}, W.encloses Y → (W.projected toModel).disks = (fun C => C.image toModel) '' W.disks :=
    fun hW => disks_model hW.1 hW.2.2.2
  have dZ : (Z.projected toModel).disks = (fun C => C.image toModel) '' Z.disks := disks_model hZ.ord hZ.disk
  have hbZ := bk_of hZ'
  have hrun : ∀ v, X'.run (σ (κ v)) = toModel (X.run (κ v)) := fun v => hσ.run _ (hkI v)
  -- the tails
  have tl : ∀ s, ∃ t : ℝ≥0, ∀ v ≥ t, ∀ (Y : Curve) (W : BankPair), LiftAt r v Y → W.encloses Y → ((Z s).part b 1).suffixOf (W s) := fun s => by
    obtain ⟨ρ, hρ⟩ := exists_seen (c := Z s) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
    obtain ⟨σ₀, h1, h2⟩ := tail_late hF hZ' s (θ := ρ b) ⟨hρ.zero ▸ hρ.mono mem0 hbI hb.1, hρ.one ▸ hρ.mono hbI mem1 hb.2⟩
    obtain ⟨t, ht⟩ := late σ₀ h1.2
    refine ⟨t, fun v hv Y W hY hW => ?_⟩
    have h3 := h2 _ (ht v hv) _ (cut v Y W hY hW).1
    have h4 := hρ.part hbI mem1 hbI.2
    rw [hρ.one] at h4
    have h5 : (((Z s).part b 1).map toModel).suffixOf ((W s).map toModel) := by rw [← h4]; exact h3
    have h6 := suffix_map ofModel_cont ofModel_inj h5
    rwa [model_back, model_back] at h6
  -- the last visit time of the tail
  set z₀ := toModel ((Z .left).run b) with hz₀
  have hz₀m : z₀ ∈ ((Z.projected toModel) .left).trace := by
    show _ ∈ ((Z .left).map model).trace
    rw [N72_2Fin.traceH (h := model)]; exact ⟨_, run_mem _ hbI, rfl⟩
  have ht₀ : ft X' z₀ < 1 := by
    refine first_lt hF (hbZ.sub hz₀m) fun e => ?_
    rw [hσ.finish] at e
    have h1 := (hZ.ord.1 .left).1 hbI mem0 ((toModel_inj e).trans (hZ.ord.1 .left).2.1.symm)
    exact hb.1.ne' h1
  have htail : ∀ x ∈ ((Z .left).part b 1).trace, ft X' (toModel x) ≤ ft X' z₀ := fun x hx => by
    rw [N15_1.trace_part _ hbI.1 hbI.2 le_rfl] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hbI.1.trans hu.1, hu.2⟩
    refine (hbZ.prec hz₀m ?_).1 ?_
    · show _ ∈ ((Z .left).map model).trace
      rw [N72_2Fin.traceH (h := model)]; exact ⟨_, run_mem _ huI, rfl⟩
    · obtain ⟨ρ, hρ⟩ := exists_seen (c := Z .left) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
      exact (hρ.precedes (run_mem _ hbI) (run_mem _ huI)).2 ((prec_iff (hZ.ord.1 .left).1 hbI huI).2 hu.1)
  obtain ⟨σ₁, a1, a2, a3⟩ := same_late hF hZ' ht₀
  obtain ⟨t₁, h1⟩ := tl .left
  obtain ⟨t₂, h2⟩ := tl .right
  obtain ⟨t₃, h3⟩ := late σ₁ a1.2
  have last : ∃ t : ℝ≥0, ∀ v ≥ t, ∀ (Y : Curve) (W : BankPair), LiftAt r v Y → W.encloses Y → ∀ C ∈ Z.disks, C.leave = pt 0 → ∃ E ∈ W.disks, E.enter = C.enter ∧
        (E.leave = Y.finish ∨ ∃ q ∈ Ioo T v, ∀ a < q, ∀ c ∈ Ioc q v, X.run (κ a) ≠ X.run (κ c)) := by
    by_cases hex : ∃ C ∈ Z.disks, C.leave = pt 0
    swap
    · exact ⟨0, fun _ _ _ _ _ _ C hC hl => absurd ⟨C, hC, hl⟩ hex⟩
    obtain ⟨C, hC, hl⟩ := hex
    have mem : ∀ {D : Chamber}, D ∈ Z.disks → D.image toModel ∈ (Z.projected toModel).disks := fun hD => dZ ▸ mem_image_of_mem _ hD
    have hle : ∀ {D : Chamber}, D.leave = pt 0 → (D.image toModel).leave = X'.finish := fun hD => by
      show toModel _ = _; rw [hσ.finish, hend, hD]
    have uni : ∀ D ∈ Z.disks, D.leave = pt 0 → D = C := fun D hD hl' => by
      by_contra hne
      have hne' : D.image toModel ≠ C.image toModel := fun e => hne (image_inj e)
      have k1 := hbZ.lt (mem hD)
      have k2 := hbZ.lt (mem hC)
      rcases hZ'.1.2.2.2.2.2.1.2.1 _ (mem hD) _ (mem hC) hne' with h4 | h4
      · have h4' : ft X' (D.image toModel).leave ≤ ft X' (C.image toModel).enter := h4
        rw [hle hl'] at h4'; rw [hle hl] at k2; exact h4'.not_gt k2
      · have h4' : ft X' (C.image toModel).leave ≤ ft X' (D.image toModel).enter := h4
        rw [hle hl] at h4'; rw [hle hl'] at k1; exact h4'.not_gt k1
    have hT1 : σ (κ T) < 1 := by rw [← hσ.one]; exact hσ.mono (hkI T) mem1 (k.lt T)
    obtain ⟨σ₂, b1, b2⟩ := last_late hF hZ' (mem hC) (hle hl) hT1
    obtain ⟨t, ht⟩ := late σ₂ b1.2
    refine ⟨t, fun v hv Y W hY hW D hD hDl => ?_⟩
    obtain rfl := uni D hD hDl
    obtain ⟨c1, c2⟩ := cut v Y W hY hW
    obtain ⟨E', hE', e1, e2⟩ := b2 _ (ht v hv) _ c1
    rw [dW hW] at hE'
    obtain ⟨E, hE, rfl⟩ := hE'
    refine ⟨E, hE, toModel_inj e1, e2.imp (fun e => toModel_inj (e.trans c2)) ?_⟩
    rintro ⟨q, hq, h4⟩
    have hq1 : q < 1 := hq.2.trans_le (hσ.mem (hkI v)).2
    obtain ⟨x, hx, rfl⟩ := hσ.surj (y := q) ⟨(hσ.mem (hkI T)).1.trans hq.1.le, hq1.le⟩
    obtain ⟨u, rfl⟩ := k.surj x ⟨hx.1, lt_of_le_of_ne hx.2 fun e => by rw [e, hσ.one] at hq1; exact lt_irrefl _ hq1⟩
    have lt : ∀ {p q : ℝ≥0}, σ (κ p) < σ (κ q) ↔ p < q := fun {p q} => (hσ.mono.lt_iff_lt (hkI p) (hkI q)).trans k.mono.lt_iff_lt
    have le : ∀ {p q : ℝ≥0}, σ (κ p) ≤ σ (κ q) ↔ p ≤ q := fun {p q} => (hσ.mono.le_iff_le (hkI p) (hkI q)).trans k.mono.le_iff_le
    refine ⟨u, ⟨lt.1 hq.1, lt.1 hq.2⟩, fun a ha c hc e => h4 _ ⟨(hσ.mem (hkI a)).1, lt.2 ha⟩ _ ⟨lt.2 hc.1, le.2 hc.2⟩ ?_⟩
    rw [hrun, hrun, e]
  obtain ⟨t₄, h4⟩ := last
  refine ⟨max T (max (max t₁ t₂) (max t₃ t₄)), le_max_left _ _, fun v hv Y W hY hW => ?_⟩
  have hv' := (le_max_right _ _).trans hv
  have hv1 := (le_max_left _ _).trans hv'
  have hv2 := (le_max_right _ _).trans hv'
  refine ⟨fun s => ?_, fun C hC hl => ?_, h4 v ((le_max_right _ _).trans hv2) Y W hY hW⟩
  · cases s
    · exact h1 v ((le_max_left _ _).trans hv1) Y W hY hW
    · exact h2 v ((le_max_right _ _).trans hv1) Y W hY hW
  · obtain ⟨c1, c2⟩ := cut v Y W hY hW
    have hs := h3 v ((le_max_left _ _).trans hv2)
    have hs0 : 0 < σ (κ v) := a1.1.trans_lt hs.1
    have hC' : C.image toModel ∈ (Z.projected toModel).disks := dZ ▸ mem_image_of_mem _ hC
    have hle : ft X' (C.image toModel).leave ≤ ft X' z₀ := htail _ hl
    have h5 := disk_same hbZ (bk_cut hs0 hs.2.le c1) (fun s z hz hzt => (a3 _ hs _ c1 s z hz hzt).2) (fun s z hz hzt => (a3 _ hs _ c1 s z hz hzt).1) hC' hle
    have h6 := end_off hF hs0 hs.2 c1 h5 (hle.trans_lt (a2.trans_lt hs.1))
    rw [dW hW] at h5
    obtain ⟨D, hD, e⟩ := h5
    obtain rfl := image_inj e
    refine ⟨hD, fun h7 => h6 ?_⟩
    rw [c2]
    show model _ ∈ closure (model '' D.U)
    rw [← model.image_closure]; exact mem_image_of_mem _ h7

end IGBlueprint.Lib.N72_0Fin.Lat
