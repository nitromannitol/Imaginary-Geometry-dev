import IGBlueprint.Lib.N64_6FinPiv

/-!
# Node 64.6: cuts of the past and contacts of the comparisons

`cutAt d t`: the past up to the time `t` in the half-plane. `piv_of_contact`: the image of a contact of the old band cuts all late `cutAt d t`.
`piv_arm`: a point which cuts `cutAt d t` lies on both arms of an earlier comparison and is not their start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Pre pre_of_ordered run_mem mem0 mem1 Seen exists_seen)
open IGBlueprint.Candidate (represents)
open IGBlueprint.Lib.N60_4Fin (Bk ft Good Lifted lifted Stops stopStep part_tr exists_lg)
open IGBlueprint.Lib.N60_3Fin (Late)

local notation "I" => unitInterval

variable {d : Fusion} {Z : BankPair} {X A : Curve} {z y : Sph} {c : Candidate} {f : SphereMap} {τ : ℝ → ℝ} {σ θ : ℝ} {t : ℝ≥0} {χ : ℝ≥0 → ℝ}

/-- The path cut at `σ` is cut by `z` at the time `θ`. -/
def Wk (X : Curve) (σ θ : ℝ) (z : Sph) : Prop :=
  θ ∈ Ioo 0 σ ∧ X.run θ = z ∧ ∀ a ∈ Icc 0 θ, ∀ b ∈ Icc θ σ, X.run a = X.run b → X.run a = z

theorem piv_part (hσ : σ ∈ Ioc (0 : ℝ) 1) : Piv (X.part 0 σ) z ↔ ∃ θ, Wk X σ θ z := by
  have hσI : σ ∈ I := Ioc_subset_Icc_self hσ
  have hr : ∀ s ∈ I, (X.part 0 σ).run s = X.run (σ * s) := fun s hs => by
    rw [N17_1Fin.part_run X hσI hs]
  constructor
  · rintro ⟨s, hs, e, h⟩
    rw [hr s (Ioo_subset_Icc_self hs)] at e
    refine ⟨σ * s, ⟨mul_pos hσ.1 hs.1, by nlinarith [hσ.1, hs.2]⟩, e, fun a ha b hb hab => ?_⟩
    have h1 : a / σ ∈ Icc 0 s := ⟨div_nonneg ha.1 hσ.1.le, by rw [div_le_iff₀ hσ.1]; linarith [ha.2, mul_comm σ s]⟩
    have h2 : b / σ ∈ Icc s 1 := ⟨by rw [le_div_iff₀ hσ.1]; linarith [hb.1, mul_comm σ s], by rw [div_le_iff₀ hσ.1]; linarith [hb.2]⟩
    have e1 : σ * (a / σ) = a := mul_div_cancel₀ _ hσ.1.ne'
    have e2 : σ * (b / σ) = b := mul_div_cancel₀ _ hσ.1.ne'
    have h3 := h _ h1 _ h2
    rw [hr _ ⟨h1.1, h1.2.trans hs.2.le⟩, hr _ ⟨hs.1.le.trans h2.1, h2.2⟩, e1, e2] at h3
    exact h3 hab
  · rintro ⟨θ, hθ, e, h⟩
    have h0 : θ / σ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hθ.1 hσ.1, by rw [div_lt_one hσ.1]; exact hθ.2⟩
    have e1 : σ * (θ / σ) = θ := mul_div_cancel₀ _ hσ.1.ne'
    refine ⟨θ / σ, h0, by rw [hr _ (Ioo_subset_Icc_self h0), e1, e], fun a ha b hb hab => ?_⟩
    have h1 : a ∈ I := ⟨ha.1, ha.2.trans h0.2.le⟩
    have h2 : b ∈ I := ⟨h0.1.le.trans hb.1, hb.2⟩
    rw [hr a h1, hr b h2] at hab
    rw [hr a h1]
    refine h _ ⟨mul_nonneg hσ.1.le ha.1, ?_⟩ _ ⟨?_, ?_⟩ hab
    · calc σ * a ≤ σ * (θ / σ) := mul_le_mul_of_nonneg_left ha.2 hσ.1.le
        _ = θ := e1
    · calc θ = σ * (θ / σ) := e1.symm
        _ ≤ σ * b := mul_le_mul_of_nonneg_left hb.1 hσ.1.le
    · nlinarith [hσ.1, hb.2]

theorem Wk.mono {σ' : ℝ} (h : Wk X σ θ z) (h1 : θ < σ') (h2 : σ' ≤ σ) : Wk X σ' θ z :=
  ⟨⟨h.1.1, h1⟩, h.2.1, fun a ha b hb => h.2.2 a ha b ⟨hb.1, hb.2.trans h2⟩⟩

/-- The condition is kept by an injective map. -/
theorem piv_seen (h : Seen X A f τ) : (Piv X z → Piv A (f z)) ∧ (Piv A y → ∃ z ∈ X.trace, y = f z ∧ Piv X z) := by
  have hmaps : ∀ s ∈ I, τ s ∈ I := fun s hs => ⟨by rw [← h.zero]; exact h.mono.monotoneOn mem0 hs hs.1, by rw [← h.one]; exact h.mono.monotoneOn hs mem1 hs.2⟩
  have hsurj : ∀ s ∈ I, ∃ r ∈ I, τ r = s := fun s hs => by
    have := intermediate_value_Icc zero_le_one h.cont.continuousOn
    rw [h.zero, h.one] at this; exact this hs
  have hio : ∀ r ∈ I, (r ∈ Ioo (0 : ℝ) 1 ↔ τ r ∈ Ioo (0 : ℝ) 1) := fun r hr => by
    have h1 := h.mono.lt_iff_lt mem0 hr
    have h2 := h.mono.lt_iff_lt hr mem1
    rw [h.zero] at h1; rw [h.one] at h2
    exact (and_congr h1 h2).symm
  constructor
  · rintro ⟨s, hs, rfl, hp⟩
    have hsI := Ioo_subset_Icc_self hs
    refine ⟨τ s, (hio s hsI).1 hs, h.run s hsI, fun a ha b hb hab => ?_⟩
    obtain ⟨a, haI, rfl⟩ := hsurj a ⟨ha.1, ha.2.trans (hmaps s hsI).2⟩
    obtain ⟨b, hbI, rfl⟩ := hsurj b ⟨(hmaps s hsI).1.trans hb.1, hb.2⟩
    rw [h.run a haI, h.run b hbI] at hab
    rw [h.run a haI, hp a ⟨haI.1, (h.mono.le_iff_le haI hsI).1 ha.2⟩ b ⟨(h.mono.le_iff_le hsI hbI).1 hb.1, hbI.2⟩
      (h.inj (run_mem _ haI) (run_mem _ hbI) hab)]
  · rintro ⟨s, hs, rfl, hp⟩
    obtain ⟨s, hsI, rfl⟩ := hsurj s (Ioo_subset_Icc_self hs)
    refine ⟨X.run s, run_mem _ hsI, h.run s hsI, s, (hio s hsI).2 hs, rfl, fun a ha b hb hab => ?_⟩
    have haI : a ∈ I := ⟨ha.1, ha.2.trans hsI.2⟩
    have hbI : b ∈ I := ⟨hsI.1.trans hb.1, hb.2⟩
    have h1 := hp (τ a) ⟨(hmaps a haI).1, h.mono.monotoneOn haI hsI ha.2⟩ (τ b) ⟨h.mono.monotoneOn hsI hbI hb.1, (hmaps b hbI).2⟩
      (by rw [h.run a haI, h.run b hbI, hab])
    rw [h.run a haI, h.run s hsI] at h1
    exact h.inj (run_mem _ haI) (run_mem _ hsI) h1

/-- The past up to the time `t`, in the half-plane. -/
def cutAt (d : Fusion) (t : ℝ≥0) : Curve := ((Fusion.r d).arc t).map (diskToHalf d.u)

theorem pole_out (h : Good d) : coverIn d.u pole ∉ half := by
  obtain ⟨χ, S⟩ := stopStep d h.fused
  have hl := S.lift _ (zero_le (a := Fusion.time d))
  have hm : (((Fusion.r d).arc 0).start) = coverDisk d.u pole := by
    have h1 := N7_4Fin.map_facts' (c := coverTrace d.u ((Fusion.r d).arc 0)) (f := coverDisk d.u) hl.2.2.2.2.1
    rw [hl.2.2.2.2.2] at h1
    exact h1.1.trans (congrArg _ hl.2.1)
  have h2 : coverIn d.u pole ∈ frontier half := by
    show diskToHalf d.u (coverDisk d.u pole) ∈ _
    rw [← hm, hl.1]
    exact N49_3Fin.toH_frontier h.fused.pos (by unfold cis; exact Complex.norm_exp_ofReal_mul_I _)
  rw [N17_2Far.isOpen_half.frontier_eq] at h2
  exact h2.2

/-- The cut path is the image of the cut old path, on which the covering map is injective. -/
theorem cut_seen (h : Good d) (S : Stops d χ) (ht : t < Fusion.time d) : ∃ τ, Seen ((old d).part 0 (χ t)) (cutAt d t) (coverIn d.u) τ := by
  obtain ⟨E, φ, L⟩ := exists_lg h.fused
  have hσ : χ t ∈ I := ⟨S.zero ▸ S.mono zero_le, (S.lt t ht).le⟩
  have htr : ((old d).part 0 (χ t)).trace = (old d).run '' Icc 0 (χ t) := part_tr _ le_rfl hσ.1 hσ.2
  have hsub : ((old d).part 0 (χ t)).trace ⊆ (old d).trace := by rw [htr]; exact image_mono (Icc_subset_Icc_right hσ.2)
  have hne : ∀ x ∈ ((old d).part 0 (χ t)).trace, x ≠ pt 0 := fun x hx e => L.old_ne h.fused (e ▸ hsub hx)
  have hc : ContinuousOn (coverDisk d.u) ((old d).part 0 (χ t)).trace := fun x hx => (N60_4Fin.cover_cont d.u (hne x hx)).continuousWithinAt
  have hi : InjOn (coverIn d.u) ((old d).part 0 (χ t)).trace := (L.cover_inj h.fused).mono (by
    rw [htr]; exact image_mono fun x hx => ⟨hx.1, hx.2.trans_lt (S.lt t ht)⟩)
  have e : cutAt d t = ((old d).part 0 (χ t)).map (coverIn d.u) := by
    have h1 := (S.lift t ht.le).2.2.2.2.2
    rw [S.stop t ht.le] at h1
    unfold cutAt
    rw [← h1]
    exact N60_4Fin.map_comp hc (N59_2Fin.continuous_diskToHalf d.u h.fused.pos).continuousOn
  rw [e]
  exact exists_seen (fun x hx => (N60_4Fin.coverIn_cont h.fused.pos (hne x hx)).continuousWithinAt) hi

/-- **A contact of the old band cuts the past.** -/
theorem piv_of_contact (h : Good d) (hZ : oldShape d Z) (hz : z ∈ Z.contacts) (h1 : z ≠ rPlus d) (h0 : z ≠ pole) :
    ∃ t₀ < Fusion.time d, ∀ t ∈ Ioo t₀ (Fusion.time d), Piv (cutAt d t) (coverIn d.u z) := by
  obtain ⟨χ, S⟩ := stopStep d h.fused
  have hZo := hZ.2.1.1
  obtain ⟨θ, hθ, rfl⟩ := (hZo.2.2.2.2.2.2.1 .left).1 hz.1
  have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 fun e => h0 (by rw [← e, ← (hZ.2.2.1 .left).2]; exact ((hZo.1 .left).2.2).symm)
  have hθ1 : θ < 1 := lt_of_le_of_ne hθ.2 fun e => h1 (by rw [e]; rfl)
  have h5 := (S.cont.continuousAt (x := Fusion.time d)).eventually (isOpen_Ioi.mem_nhds (show θ < χ (Fusion.time d) by rw [S.one]; exact hθ1))
  obtain ⟨m, hm, h6⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' h.fused.time).1 (nhdsWithin_le_nhds (s := Iic (Fusion.time d)) h5)
  refine ⟨m, hm, fun t ht => ?_⟩
  have hχ : θ < χ t := h6 ⟨ht.1, ht.2.le⟩
  obtain ⟨τ, hτ⟩ := cut_seen h S ht.2
  refine (piv_seen (y := pole) hτ).1 ((piv_part ⟨hθ0.trans hχ, (S.lt t ht.2).le⟩).2 ⟨θ, ⟨hθ0, hχ⟩, rfl, fun a ha b hb => ?_⟩)
  exact wk_of_contact hZo hz hθ rfl a ha b ⟨hb.1, hb.2.trans (S.lt t ht.2).le⟩

/-- **A cut of the past lies on both arms of an earlier comparison.** -/
theorem piv_arm {B : Set Candidate} (h : Good d) (hL : ∀ c ∈ B, ∀ t < Fusion.time d, represents c d.K d.w d.u d.g t → Late d c t)
    (hD : ∀ a b : ℝ≥0, a < b → b ≤ Fusion.time d → ∃ t ∈ Ioo a b, ∃ c ∈ B, represents c d.K d.w d.u d.g t)
    (ht : t < Fusion.time d) (hy : Piv (cutAt d t) y) (hyh : y ∈ half) :
    ∃ v < t, ∃ c ∈ B, represents c d.K d.w d.u d.g v ∧ ∀ s, y ∈ (c.originalArm d.K d.w d.g s).trace ∧ y ≠ (c.originalArm d.K d.w d.g s).start ∧
      y ≠ (c.originalArm d.K d.w d.g s).finish ∧ (c.originalArm d.K d.w d.g s).trace ⊆ (cutAt d t).trace := by
  obtain ⟨χ, S⟩ := stopStep d h.fused
  obtain ⟨E, φ, L⟩ := exists_lg h.fused
  obtain ⟨τ, hτ⟩ := cut_seen h S ht
  have hσ : χ t ∈ I := ⟨S.zero ▸ S.mono zero_le, (S.lt t ht).le⟩
  have hpole : (old d).run 0 = pole := h.turn.1.2.1
  obtain ⟨z, hz, rfl, hp⟩ := (piv_seen (z := pole) hτ).2 hy
  have hσ0 : 0 < χ t := by
    refine lt_of_le_of_ne hσ.1 fun e => pole_out h ?_
    rw [part_tr _ le_rfl hσ.1 hσ.2, ← e, Icc_self, image_singleton, hpole] at hz
    rwa [mem_singleton_iff.1 hz] at hyh
  obtain ⟨θ, hW⟩ := (piv_part ⟨hσ0, hσ.2⟩).1 hp
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne zero_le fun e => ?_
    rw [← e, S.zero] at hσ0; exact lt_irrefl _ hσ0
  have h5 := (S.cont.continuousAt (x := t)).eventually (isOpen_Ioi.mem_nhds (show θ < χ t from hW.1.2))
  obtain ⟨m, hm, h6⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' ht0).1 (nhdsWithin_le_nhds (s := Iic t) h5)
  obtain ⟨v, hv, c, hcB, hr⟩ := hD m t hm ht.le
  have hvT := hv.2.trans ht
  obtain ⟨W, hl⟩ := lifted h.fused (hL c hcB v hvT hr)
  have hχ : θ < χ v := h6 ⟨hv.1, hv.2.le⟩
  have hχt : χ v ≤ χ t := S.mono hv.2.le
  have hχI : χ v ∈ I := ⟨(hW.1.1.trans hχ).le, (S.lt v hvT).le⟩
  have hWo := hl.enc.1
  rw [S.stop v hvT.le] at hWo
  have hPr := pre_of_ordered hWo
  obtain ⟨r, hr0, hrz, hrw⟩ := (piv_part ⟨hW.1.1.trans hχ, hχI.2⟩).2 ⟨θ, hW.mono hχ hχt⟩
  have hrI := Ioo_subset_Icc_self hr0
  have hfin : z ≠ ((old d).part 0 (χ v)).finish := fun e => by
    obtain ⟨u, hu⟩ := encard_eq_one.1 (hPr.once ((old d).part 0 (χ v)).finish
      ⟨(hPr.walk .left).2.1 ▸ run_mem _ mem0, (hPr.walk .right).2.1 ▸ run_mem _ mem0⟩)
    have h1 : r ∈ ((old d).part 0 (χ v)).times ((old d).part 0 (χ v)).finish := ⟨hrI, hrz.trans e⟩
    have h2 : (1 : ℝ) ∈ ((old d).part 0 (χ v)).times ((old d).part 0 (χ v)).finish := ⟨mem1, rfl⟩
    rw [hu] at h1 h2
    exact hr0.2.ne (h1.trans h2.symm)
  have htr : ((old d).part 0 (χ v)).trace ⊆ ((old d).part 0 (χ t)).trace := by
    rw [part_tr _ le_rfl hχI.1 hχI.2, part_tr _ le_rfl hσ.1 hσ.2]
    exact image_mono (Icc_subset_Icc_right hχt)
  refine ⟨v, hv.2, c, hcB, hr, fun s => ?_⟩
  have hsub : (W s).trace ⊆ ((old d).part 0 (χ t)).trace := (hPr.back s).1.trans htr
  obtain ⟨ρ, hρ⟩ := exists_seen (hτ.cts.mono hsub) (hτ.inj.mono hsub)
  have hzW : z ∈ (W s).trace := by
    have := bank_wk hWo hrI (fun a ha b hb hab => (hrw a ha b hb hab).trans hrz.symm) s
    rwa [hrz] at this
  have hst : ((W s).map (coverIn d.u)).start = coverIn d.u ((old d).part 0 (χ v)).finish := by
    have h1 := hρ.run 0 mem0
    rw [hρ.zero] at h1
    exact h1.trans (congrArg _ (hPr.walk s).2.1)
  have hfi : ((W s).map (coverIn d.u)).finish = coverIn d.u pole := by
    have h1 := hρ.run 1 mem1
    rw [hρ.one] at h1
    refine h1.trans (congrArg _ ((hPr.walk s).2.2.trans ?_))
    rw [← S.stop v hvT.le]; exact (S.lift v hvT.le).2.1
  rw [hl.arm s, hst, hfi, hρ.trace, hτ.trace]
  exact ⟨mem_image_of_mem _ hzW, fun e => hfin (hτ.inj hz (htr (run_mem _ mem1)) e), fun e => pole_out h (e ▸ hyh), image_mono hsub⟩

end IGBlueprint.Lib.N64_6Fin
