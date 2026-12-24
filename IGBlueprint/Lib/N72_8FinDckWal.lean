import IGBlueprint.Lib.N72_8FinDckVst
import IGBlueprint.Lib.N72_7FinFkrDefs
import IGBlueprint.Lib.N72_7FinFnrBnk

/-!
# Node 72.8, the deck lemma: the clock from the start of the bank

`emb_up_cl`: the lifted chart one turn up, on the closed half-plane. `wall_clock`: if the left wall is the right wall one turn up as far as the copy of the foot (`Copied`), the left
bank up to this point is the right bank one turn up. `full_clock`: with `deck_clock`, one clock for all times up to the start of the lap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Dck

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good shape banks real_cl)
open IGBlueprint.Lib.N72_3Fin.Lap (dn em)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (Cur TipIn emb_em)
open IGBlueprint.Lib.N72_7Fin.Fkr (Copied)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {c : ℝ}

/-- **The lifted chart one turn up.** -/
theorem emb_up_cl (hg : Good p x.1) (hd : d.record p x) {z : Sph} (hz : z ∈ closure half) : d.embed (translate 1 z) = up (d.embed z) := by
  by_cases h : z = pole
  · have h1 : d.embed pole = pt 0 := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.1; exact h1
    rw [h, show translate 1 pole = pole from rfl, h1, up_zero]
  · obtain ⟨w, hw, rfl⟩ := N72_3Fin.Lap.cl_im hz h
    have h1 := N72_3Fin.Lap.em_int (T := T p x.1) hg.sound.gen w 1
    rw [Int.cast_one] at h1
    rw [N59_2Fin.translate_pt, N72_7Fin.Fnr.emb_pt hg hd (by simpa using hw), N72_7Fin.Fnr.emb_pt hg hd hw, up_dn, h1]
    rw [mul_one]

/-- **Up to the copy of the foot** the left bank runs along the right bank one turn up. -/
theorem wall_clock (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hC : Copied d) (hcI : c ∈ Ioo (0 : ℝ) 1)
    (e : (banks p x .left).run c = d.lap.start) {v t₀ : ℝ} (hv : v ∈ Ioo (0 : ℝ) c) (ev : (banks p x .left).run v = d.embed (realPt (1 + d.foot)))
    (ht : t₀ ∈ Ioo (0 : ℝ) 1) (et : (banks p x .right).run t₀ = d.embed (realPt d.foot)) :
    ∃ ν : ℝ → ℝ, ContinuousOn ν (Icc 0 v) ∧ StrictMonoOn ν (Icc 0 v) ∧ ν 0 = 0 ∧ ν v = t₀ ∧ ∀ r ∈ Icc 0 v, (banks p x .left).run r = up ((banks p x .right).run (ν r)) := by
  obtain ⟨hLs, -⟩ := bank_half hs .left
  obtain ⟨hRs, -⟩ := bank_half hs .right
  obtain ⟨c', hc', e1, h0⟩ := wall_part hg hp hs hd .left
  obtain rfl : c' = c := hLs (Ioo_subset_Icc_self hc') (Ioo_subset_Icc_self hcI) (e1.trans e.symm)
  obtain ⟨t', ht', e2, h1⟩ := wall_part hg hp hs hd .right
  obtain rfl : t' = t₀ := hRs (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self ht) (e2.trans et.symm)
  obtain ⟨b, hb, h2⟩ := hC
  have hE := N72_7Fin.emb_cont hd.rcd
  have hW : ∀ s, (d.walls s).trace ⊆ closure half := fun s => (hd.root.walls s).2.2.1.trans hd.root.sub
  obtain ⟨τ, hτ⟩ := N62_7Fin.exists_clocked (F := fun u => d.embed ((d.walls .left).run u))
    (hE.comp (N17_2Window.continuous_run _).continuousOn fun u hu => hW .left ⟨u, hu, rfl⟩)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have hsub : Icc 0 b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hbI.2
  have hT : Continuous (translate 1) := N5_2.continuous_translate 1
  -- the piece
  have hP : (banks p x .left).part 0 (c' * τ b) = ((banks p x .right).part 0 t').map up := by
    have q1 := N47_2Fin.part_of (d := (d.walls .left).map d.embed) hbI.1 (hτ.cont.mono hsub) (hτ.mono.mono hsub) fun u hu => hτ.run u (hsub hu)
    have q2 : (banks p x .left).part (c' * τ 0) (c' * τ b) = ((d.walls .left).part 0 b).map d.embed := by
      rw [N60_4Fin.part_map le_rfl hbI.1 hbI.2 (hE.mono (hW .left)), ← q1, ← h0, N50_2Fin.TailE.part_part _ ⟨hcI.1.le, hcI.2.le⟩ (hτ.maps h0I) (hτ.maps hbI)]
    rw [hτ.zero, mul_zero] at q2
    have hm : MapsTo (translate 1) (closure half) (closure half) := fun z hz => by
      by_cases h : z = pole
      · rw [h]; exact N17_2Chart.pole_mem
      · obtain ⟨w, hw, rfl⟩ := N72_3Fin.Lap.cl_im hz h
        exact N4_5.pt_mem_closure_half (by simpa using hw)
    rw [q2, h2, h1, N60_4Fin.map_comp hT.continuousOn (hE.mono (by rintro _ ⟨z, hz, rfl⟩; exact hm (hW .right hz))),
      N60_4Fin.map_comp (hE.mono (hW .right)) up_cont.continuousOn]
    exact N60_4Fin.map_congr fun z hz => emb_up_cl hg hd.rcd (hW .right hz)
  have hτb := hτ.maps hbI
  have e3 : c' * τ b = v := by
    refine hLs ⟨mul_nonneg hcI.1.le hτb.1, by nlinarith [hτb.1, hτb.2, hcI.1, hcI.2]⟩ ⟨hv.1.le, (hv.2.trans hcI.2).le⟩ ?_
    have h3 := congrArg Curve.finish hP
    rw [N60_4Fin.part_finish, N62_6Fin.finish_map' up_cont.continuousOn, N60_4Fin.part_finish, et] at h3
    rw [h3, ev, ← emb_up hg hd.rcd (1 + d.foot), add_sub_cancel_left]
  rw [e3] at hP
  -- the clock
  have hD : Continuous (coverShift (-1)) := N59_2Fin.continuous_coverShift (-1)
  have hP' : ((banks p x .left).part 0 v).map (coverShift (-1)) = (banks p x .right).part 0 t' := by
    rw [hP, N60_4Fin.map_comp up_cont.continuousOn hD.continuousOn]
    exact N60_4Fin.map_self fun y _ => N59_2Fin.coverShift_neg 1 y
  obtain ⟨-, ν, m1, m2, m3, m4, m5⟩ := N72_6Fin.Car.exists_clock hLs hRs le_rfl hv.1.le (hv.2.trans hcI.2).le le_rfl ht.1 ht.2.le hD.continuousOn hP'
  have m6 : ∀ r ∈ Icc 0 v, (banks p x .left).run r = up ((banks p x .right).run (ν r)) := fun r hr => by
    rw [m5 r hr]; exact (N59_2Fin.shift_neg' 1 _).symm
  have h01 : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (hv.2.trans hcI.2).le
  exact ⟨ν, m1, fun r hr r' hr' h => (m2 hr hr' h.le).lt_of_ne fun h3 => h.ne (hLs (h01 hr) (h01 hr') (by rw [m6 r hr, m6 r' hr', h3])), m3, m4, m6⟩

/-- **One clock up to the start of the lap.** -/
theorem full_clock (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hc : p.c = crit p.K) (hT : TipIn p x.1) (hC : Copied d)
    (hcI : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x .left).run c = d.lap.start) : ∃ v ∈ Ioo (0 : ℝ) c, (banks p x .left).run v = d.embed (realPt (1 + d.foot)) ∧
      ∃ μ : ℝ → ℝ, (∀ v₀ ∈ Ioo (0 : ℝ) c, Rides (banks p x .right) (banks p x .left) v₀ c μ) ∧ (banks p x .right).run (μ v) = d.embed (realPt d.foot) ∧
        (banks p x .right).run (μ c) = d.embed (realPt (-1)) ∧ (∀ l ∈ Ioo 0 (μ v), ∃ l' ∈ Ioo 0 v, μ l' = l) ∧
        ∀ y ∈ Icc 0 (1 + d.foot), ∃ r ∈ Icc v c, (banks p x .left).run r = d.embed (realPt y) := by
  obtain ⟨v, hv, ev, hsur, μ, h, h1, h2⟩ := deck_clock hg hp hs hd hc hT hcI e
  have hvI : v ∈ Icc v c := ⟨le_rfl, hv.2.le⟩
  obtain ⟨ν, m1, m2, m3, m4, m5⟩ := wall_clock hg hp hs hd hC hcI e hv ev (h.maps hvI) h1
  set κ : ℝ → ℝ := fun r => if r ≤ v then ν r else μ r with hκ
  have k1 : EqOn κ ν (Icc 0 v) := fun r hr => ite_eq_left hr.2
  have k2 : EqOn κ μ (Icc v c) := fun r hr => by
    rcases hr.1.eq_or_lt with h3 | h3
    · rw [← h3, k1 ⟨hv.1.le, le_rfl⟩, m4]
    · exact ite_eq_right (not_le.2 h3)
  have hU : Icc 0 v ∪ Icc v c = Icc 0 c := Icc_union_Icc_eq_Icc hv.1.le hv.2.le
  have c1 : ContinuousOn κ (Icc 0 c) := by
    rw [← hU]; exact (m1.congr k1).union_of_isClosed (h.cont.congr k2) isClosed_Icc isClosed_Icc
  have c2 : StrictMonoOn κ (Icc 0 c) := by
    rw [← hU]; exact (m2.congr k1.symm).union (h.mono.congr k2.symm) ⟨⟨hv.1.le, le_rfl⟩, fun r hr => hr.2⟩ ⟨hvI, fun r hr => hr.1⟩
  have hcc : c ∈ Icc v c := ⟨hv.2.le, le_rfl⟩
  have z0 : (0 : ℝ) ∈ Icc 0 v := ⟨le_rfl, hv.1.le⟩
  have k0 : κ 0 = 0 := by rw [k1 z0, m3]
  have kc : κ c < 1 := by rw [k2 hcc]; exact (h.maps hcc).2
  refine ⟨v, hv, ev, κ, fun v₀ hv₀ => ⟨hv₀.2, hv₀.1.le, hcI.2, c1.mono (Icc_subset_Icc hv₀.1.le le_rfl), c2.mono (Icc_subset_Icc hv₀.1.le le_rfl), fun r hr => ⟨?_, ?_⟩, fun r hr => ?_⟩,
    by rw [k2 hvI, h1], by rw [k2 hcc, h2], fun l hl => ?_, hsur⟩
  · rw [← k0]; exact c2 ⟨le_rfl, hcI.1.le⟩ ⟨hv₀.1.le.trans hr.1, hr.2⟩ (hv₀.1.trans_le hr.1)
  · exact (c2.monotoneOn ⟨hv₀.1.le.trans hr.1, hr.2⟩ ⟨hcI.1.le, le_rfl⟩ hr.2).trans_lt kc
  · rcases le_total r v with h3 | h3
    · have h4 : r ∈ Icc 0 v := ⟨hv₀.1.le.trans hr.1, h3⟩
      rw [k1 h4]; exact m5 r h4
    · have h4 : r ∈ Icc v c := ⟨h3, hr.2⟩
      rw [k2 h4]; exact h.run r h4
  · have h3 := intermediate_value_Ioo hv.1.le (c1.mono (Icc_subset_Icc le_rfl hv.2.le))
    rw [k0] at h3
    obtain ⟨l', hl', e'⟩ := h3 hl
    exact ⟨l', hl', e'⟩

end IGBlueprint.Lib.N72_8Fin.Dck
