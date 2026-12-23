import IGBlueprint.Lib.N72_8FinDckOld
import IGBlueprint.Lib.N72_8FinCprGeo
import IGBlueprint.Lib.N72_7FinCwaTip
import IGBlueprint.Lib.N72_7FinFnrAsm
import IGBlueprint.Lib.N72_7FinAbvAsm
import IGBlueprint.Lib.N72_8FinRealDefs

/-!
# Node 72.8: `CopyReal`

`emb_up`: the lifted chart one turn up. `deck_clock`: along the copy of the lap the left bank runs along the right bank one turn up. `copy_clear`: so between any two inner points of
the copy it is a clear walk. `copyReal`: a real point of the copy is not the copy of the foot, which lies over the open disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl markedLaw markedWord banks shape)
open IGBlueprint.Lib.N72_3Fin.Lap (dn em)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full SecantLift exists_sm)
open IGBlueprint.Lib.N72_7Fin (Cur seam bank_tail TipIn lap_start emb_em em_down em_tip em_im)

variable {p : ConeProfile} {S S' : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {c : ℝ}

theorem up_dn (w : ℂ) : up (dn w) = dn (w + 2 * π) := by
  show exchange (translate (fullTurn * ((1 : ℤ) : ℂ)) (exchange (exchange (pt w)))) = exchange (pt (w + 2 * π))
  rw [N3_2.exchange_exchange, N59_2Fin.translate_pt]
  congr 3; unfold fullTurn; push_cast; ring

theorem emb_up (hg : Good p x.1) (hd : d.record p x) (y : ℝ) : up (d.embed (realPt (y - 1))) = d.embed (realPt y) := by
  rw [(emb_em hg hd).2, (emb_em hg hd).2, up_dn, em_down hg, sub_add_cancel]

/-- **At the critical weight the lap goes from a negative to a positive point.** -/
theorem lap_ends (hg : Good p x.1) (hd : Cur p S x d) (hc : p.c = crit p.K) (hT : TipIn p x.1) :
    (∃ t₀ < 0, d.embed (realPt 0) = realPt t₀) ∧ ∃ t₁ > 0, d.embed (realPt (-1)) = realPt t₁ := by
  obtain ⟨-, hem⟩ := emb_em hg hd.rcd
  obtain ⟨-, l2⟩ := lap_start hd.rcd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c2⟩ := hd.lap
  have hf : coneProjection (d.embed (realPt 0)) ∈ frontier disc := by
    have := (c2 hc).1
    obtain ⟨k1, k2⟩ := N72_5Fin.emb_zero hg hd.rcd
    rwa [l2, k2, ← k1] at this
  set r : ℝ := (em x.1.W (T p x.1) ((0 : ℝ) : ℂ)).re with hr
  have h0 : em x.1.W (T p x.1) ((0 : ℝ) : ℂ) = (r : ℂ) := Complex.ext (by simp [hr]) (by rw [Complex.ofReal_im]; exact em_im hg hd.rcd hf)
  have hrm : r ∈ Ioo 0 (2 * π) := by rw [hr, em_tip hg]; exact hT
  have h1 : em x.1.W (T p x.1) ((-1 : ℝ) : ℂ) = ((r - 2 * π : ℝ) : ℂ) := by
    have := em_down hg 0
    rw [zero_sub, h0] at this
    rw [this]; push_cast; ring
  refine ⟨⟨-r⁻¹, neg_lt_zero.2 (inv_pos.2 hrm.1), ?_⟩, -(r - 2 * π)⁻¹, neg_pos.2 (inv_lt_zero.2 (by linarith [hrm.2])), ?_⟩
  · rw [hem, h0, N72_7Fin.dn_real hrm.1.ne']
  · rw [hem, h1, N72_7Fin.dn_real (by linarith [hrm.2])]

/-- **Along the copy of the lap the left bank runs along the right bank one turn up.** -/
theorem deck_clock (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hc : p.c = crit p.K) (hT : TipIn p x.1) (hcI : c ∈ Ioo (0 : ℝ) 1)
    (e : (banks p x .left).run c = d.lap.start) : ∃ v ∈ Ioo (0 : ℝ) c, (banks p x .left).run v = d.embed (realPt (1 + d.foot)) ∧
      (∀ y ∈ Icc 0 (1 + d.foot), ∃ r ∈ Icc v c, (banks p x .left).run r = d.embed (realPt y)) ∧
      ∃ μ : ℝ → ℝ, Rides (banks p x .right) (banks p x .left) v c μ ∧ (banks p x .right).run (μ v) = d.embed (realPt d.foot) ∧
        (banks p x .right).run (μ c) = d.embed (realPt (-1)) := by
  obtain ⟨v, hv, ev, hsur, κ, κ1, κ2, κ3, -, κ4⟩ := Cpr.copy_clock hg hp hs hd hc hcI e
  obtain ⟨c', hc', e1, a, ha, e2⟩ := bank_tail hg hp hs hd .right
  obtain ⟨hRs, hRh⟩ := bank_half hs .right
  obtain ⟨hZ, -⟩ := N72_5Fin.rec_old hg hd.rcd
  have hOs := (hZ.1.1 .right).1
  have hOf : (d.old .right).finish = pole := (hZ.1.1 .right).2.2.trans hg.old_lift.start
  have i0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hEi := (emb_em hg hd.rcd).1
  have hinj : ∀ {y y' : ℝ}, d.embed (realPt y) = d.embed (realPt y') → y = y' := fun h => N72_3Fin.real_inj (hEi (real_cl _) (real_cl _) h)
  obtain ⟨-, t₁, -, h1⟩ := lap_ends hg hd hc hT
  have hvI : v ∈ Icc v c := ⟨le_rfl, hv.2.le⟩
  have hcc : c ∈ Icc v c := ⟨hv.2.le, le_rfl⟩
  have eo : (d.old .right).run a = d.embed (realPt d.foot) := by
    rw [← N60_4Fin.part_start _ a 1, ← e2, N60_4Fin.part_start]; exact e1
  have ekv : (d.old .right).run (κ v) = d.embed (realPt d.foot) := by
    obtain ⟨y, -, h2, h3⟩ := κ4 v hvI
    have := hinj (h2.symm.trans ev)
    rw [h3, this]; congr 2; ring
  have ekc : (d.old .right).run (κ c) = d.embed (realPt (-1)) := by
    obtain ⟨y, -, h2, h3⟩ := κ4 c hcc
    have := hinj (h2.symm.trans (e.trans (lap_start hd.rcd).1))
    rw [h3, this]; norm_num
  have hkv := κ3 (show v ∈ Ico v c from ⟨le_rfl, hv.2⟩)
  obtain rfl : κ v = a := hOs (Ioo_subset_Icc_self hkv) ha (ekv.trans eo.symm)
  have hkc1 : κ c < 1 := by
    have h2 : κ c ∈ closure (Ioo (0 : ℝ) 1) := by
      have h3 : c ∈ closure (Ico v c) := by rw [closure_Ico hv.2.ne]; exact hcc
      exact ((κ1 c hcc).mono Ico_subset_Icc_self).mem_closure h3 κ3
    rw [closure_Ioo zero_ne_one] at h2
    refine h2.2.lt_of_ne fun h3 => ?_
    have h4 : (d.old .right).run (κ c) = pole := by rw [h3]; exact hOf
    rw [ekc, h1] at h4
    exact OnePoint.coe_ne_infty _ h4
  have hk : MapsTo κ (Icc v c) (Ico (κ v) 1) := fun r hr => ⟨κ2.monotoneOn hvI hr hr.1, (κ2.monotoneOn hr hcc hr.2).trans_lt hkc1⟩
  obtain ⟨ν, hν⟩ := exists_sm (A := d.old .right) (B := banks p x .right) ⟨hkv.1.le, hkv.2⟩ ⟨hc'.1.le, hc'.2⟩ (fun h => one_ne_zero (hOs i1 i0 h)) (fun h => one_ne_zero (hRs i1 i0 h)) e2.symm
  have hk' : MapsTo κ (Icc v c) (Icc (κ v) 1) := fun r hr => Ico_subset_Icc_self (hk hr)
  have hκI : κ v ∈ Icc (κ v) 1 := hk' hvI
  have h1I : (1 : ℝ) ∈ Icc (κ v) 1 := ⟨hkv.2.le, le_rfl⟩
  refine ⟨v, hv, ev, hsur, fun r => ν (κ r), ⟨hv.2, hv.1.le, hcI.2, hν.cont.comp κ1 hk', fun r hr r' hr' h => hν.mono (hk' hr) (hk' hr') (κ2 hr hr' h), fun r hr => ⟨?_, ?_⟩, fun r hr => ?_⟩,
    (hν.run _ hκI).trans ekv, (hν.run _ (hk' hcc)).trans ekc⟩
  · exact hc'.1.trans_le (by rw [← hν.zero]; exact hν.mono.monotoneOn hκI (hk' hr) (hk hr).1)
  · show ν (κ r) < 1
    conv_rhs => rw [← hν.one]
    exact hν.mono (hk' hr) h1I (hk hr).2
  · obtain ⟨y, -, h2, h3⟩ := κ4 r hr
    rw [h2, hν.run _ (hk' hr), h3, emb_up hg hd.rcd]

/-- **The deck lemma for the banks.** The clock may begin before the copy of the foot. -/
theorem deck_bank {W : SphereMap → Region → Prop} (hW : ∀ f O, W f O → W (up ∘ f) O) {E E' : Set Sph} (hE : ∀ y, up y ∈ E' → y ∈ E) (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S' x d)
    (hc : p.c = crit p.K) (hT : TipIn p x.1) (e : (banks p x .left).run c = d.lap.start) {v : ℝ} {μ : ℝ → ℝ} (h : Rides (banks p x .right) (banks p x .left) v c μ)
    (hμ : (banks p x .right).run (μ c) = d.embed (realPt (-1))) {l r : ℝ} (hl : v < l) (hlr : l < r) (hr : r < c)
    (H : PasE E (NoPole W) p (dS S (dual p.K) π) x (Side.right.θ+π) (banks p x .right) (μ l) (μ r)) : PasE E' W p S x (Side.left.θ+π) (banks p x .left) l r := by
  obtain ⟨hRs, hRh⟩ := bank_half hs .right
  obtain ⟨hLs, hLh⟩ := bank_half hs .left
  obtain ⟨⟨t₀, h0, e0⟩, t₁, h1, e1⟩ := lap_ends hg hd hc hT
  have hr' : p.r = π * chi (dual p.K) := by
    have : p.r = p.a₀ := by rw [← N72_3Fin.crit_iff hp]; exact hc
    rw [this]; unfold ConeProfile.a₀ period; ring
  have := deck hW hE (N72_3Fin.hK0 hp) hc hr' hRs hRh hLs hLh h
    (fun α β hα hβ => sec_up hRs hRh hLs hLh h (e.trans ((lap_start hd.rcd).1.trans e0)) h0 (hμ.trans e1) h1 hα hβ) hl hlr hr H
  rwa [show Side.right.θ + π + π = Side.left.θ + π by simp [Side.θ, Side.sign]; ring] at this

theorem wfr_up : ∀ f O, Wfr f O → Wfr (up ∘ f) O := fun _ _ h y hy => up_front (h y hy)

/-- **The left bank is a clear walk between any two inner points of the copy of the lap** (not random). -/
theorem copy_clear (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S' x d) (hL : LateN p (dS S (dual p.K) π) x) (hc : p.c = crit p.K) (hT : TipIn p x.1)
    (hcI : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x .left).run c = d.lap.start) {t y : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) (hy : y ∈ Ico 0 (1 + d.foot))
    (ey : (banks p x .left).run t = d.embed (realPt y)) : Seen p S x .left (banks p x .left) t := by
  obtain ⟨v, hv, ev, hsur, μ, h, hμv, hμc⟩ := deck_clock hg hp hs hd hc hT hcI e
  obtain ⟨hLs, -⟩ := bank_half hs .left
  obtain ⟨hRs, -⟩ := bank_half hs .right
  obtain ⟨r, hr, er⟩ := hsur y ⟨hy.1, hy.2.le⟩
  have h01 : ∀ r ∈ Icc v c, r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hv.1.le.trans hr.1, hr.2.trans hcI.2.le⟩
  obtain rfl : r = t := hLs (h01 r hr) ⟨ht.1.le, (ht.2.trans hcI.2).le⟩ (er.trans ey.symm)
  have hvr : v < r := hr.1.lt_of_ne fun h1 => by
    have h2 : d.embed (realPt y) = d.embed (realPt (1 + d.foot)) := by rw [← er, ← h1, ev]
    exact hy.2.ne (N72_3Fin.real_inj ((emb_em hg hd.rcd).1 (real_cl _) (real_cl _) h2))
  obtain ⟨l, hl⟩ := exists_between hvr
  obtain ⟨r', hr'⟩ := exists_between ht.2
  have hlI : l ∈ Icc v c := ⟨hl.1.le, (hl.2.trans ht.2).le⟩
  have hrI : r' ∈ Icc v c := ⟨(hvr.trans hr'.1).le, hr'.2.le⟩
  obtain ⟨c', hc', e1, hF⟩ := tailN_follows hg hp hs hd hL .right
  have hvI : v ∈ Icc v c := ⟨le_rfl, hv.2.le⟩
  obtain rfl : c' = μ v := hRs (Ioo_subset_Icc_self hc') (Ioo_subset_Icc_self (h.maps hvI)) (e1.trans hμv.symm)
  exact ⟨l, ⟨hv.1.trans hl.1, hl.2⟩, r', ⟨hr'.1, hr'.2.trans hcI.2⟩, (deck_bank (E := ∅) (E' := ∅) wfr_up (fun _ h => h) hg hp hs hd hc hT e h hμc hl.1 (hl.2.trans hr'.1) hr'.2
    (pasE_of (hF _ ⟨h.mono hvI hlI hl.1, (h.maps hlI).2⟩ _ ⟨h.mono hlI hrI (hl.2.trans hr'.1), (h.maps hrI).2⟩))).pas⟩

/-- **At the critical weight the left bank is seen at the real points of the copy of the lap.** -/
theorem copyReal (h42 : N72_2Fin.Open42_2L) : CopyReal := by
  intro p hp S hS
  by_cases hc : p.c = crit p.K
  swap
  · exact ae_of_all _ fun x _ _ d _ t _ ⟨_, _, _, _, _, _, _, _, h⟩ => absurd (h.1 trivial).1 hc
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1.1
  filter_upwards [lateN h42 hp (full_dS hk hS π), N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp),
    N72_3Fin.pairStep p hp _ (N72_7Fin.tipSide p hp hc)] with x hL hx hT hf hs d hd t ht hR
  obtain ⟨c, hcI, e, htc, y, z, ey, ez, hy⟩ := hR
  have hy := (hy.1 trivial).2.2
  refine copy_clear (hx hf) hp hs hd hL hc (hT hf) hcI e htc ⟨hy.1, hy.2.lt_of_ne fun h => ?_⟩ ey
  have h1 := N72_7Fin.Fnr.foot_disc hd
  rw [← N72_7Fin.cone_turn hd.rcd, add_comm, ← h, ← ey, ez] at h1
  have hz : z ≠ 0 := fun h0 => by
    have h2 : (banks p x .left).run t = pt 0 := by rw [ez, h0]; rfl
    obtain ⟨b1, b2⟩ := bank_half hs .left
    exact ht.1.ne' (b1 (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ (h2.trans b2.1.symm))
  exact N72_7Fin.cone_real hz h1

end IGBlueprint.Lib.N72_8Fin.Dck
