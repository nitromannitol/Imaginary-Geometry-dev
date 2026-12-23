import IGBlueprint.Lib.N51_3FinPop
import IGBlueprint.Lib.HydroTrack

/-!
# Node 51.3: each boundary branch swallows a small set in each time interval

`Pops c v`: in each time interval there are times `q ≤ r` and an open set `O` which at the time `q` is in the domain at the target `v`, such that at
the time `r` the component of each point of `O` off the path is in a compact subset of the open half-plane.
`branch_pops`: this holds for each branch to a boundary point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull fwdMapInv)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice)
open IGBlueprint.Lib.N33_1FinHo
open IGBlueprint.Lib.N33_1Fin (real_cont real_zero real_eta)
open IGBlueprint.Lib.N36_2Fin (Past)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N51_1Fin.Tre (targetMap_inj)

local notation "ℍp" => QuantumZipper.H

/-- The curve swallows a small set in each time interval. -/
def Pops (c : Curve) (v : Sph) : Prop := ∀ s t, 0 ≤ s → s < t → t ≤ 1 → ∃ q r, s < q ∧ q ≤ r ∧ r < t ∧ ∃ O E : Set Sph,
  IsOpen O ∧ O.Nonempty ∧ (∃ W ⊆ half \ Past c q, IsPreconnected W ∧ v ∈ closure W ∧ O ⊆ W) ∧ IsCompact E ∧ E ⊆ half ∧
    ∀ x ∈ O, x ∉ Past c r → connectedComponentIn (half \ Past c r) x ⊆ E

theorem half_diff (A : Set ℂ) : half \ pt '' A = pt '' (ℍp \ A) := by
  exact (image_sdiff (f := pt) OnePoint.coe_injective ℍp A).symm

/-- **A chord** has the property. -/
theorem pops_of {a : Stage} (ha : Nice a) (hh : Halves a) (hf : Fresh a.path) : Pops a.path pole := by
  obtain ⟨φ, hφ⟩ := N33_1FinHo.clocked ha
  intro s t hs hst ht
  have lift : ∀ x, 0 ≤ x → x ≤ 1 → ∃ u ∈ unitInterval, φ u = x := fun x h1 h2 => hφ.surj (show x ∈ unitInterval from ⟨h1, h2⟩)
  obtain ⟨u1, hu1, e1⟩ := lift ((2 * s + t) / 3) (by linarith) (by linarith)
  obtain ⟨u2, hu2, e2⟩ := lift ((s + 2 * t) / 3) (by linarith) (by linarith)
  have mono : ∀ {x y}, x ∈ unitInterval → y ∈ unitInterval → φ x < φ y → x < y := fun {x y} hx hy h => by
    by_contra! h'; exact absurd (hφ.mono hy hx h') (not_le.2 h)
  obtain ⟨r0, hr0, hr1, -⟩ := hf (φ u1) (φ u2) (hφ.maps hu1).1 (by linarith) (hφ.maps hu2).2
  obtain ⟨u0, hu0, rfl⟩ := lift r0 ((hφ.maps hu1).1.trans hr0.1.le) (hr0.2.le.trans (hφ.maps hu2).2)
  have h10 := mono hu1 hu0 hr0.1
  have h02 := mono hu0 hu2 hr0.2
  have h0' : u0 < 1 := h02.trans_le hu2.2
  set u3 := (u0 + u2) / 2 with hu3
  have h3 : u3 < 1 := by linarith [hu2.2]
  rw [hφ.run u0 hu0, from_lt h0'] at hr1
  have hz : 0 < (gm a (u0 / (1 - u0))).im := by
    obtain ⟨z, hz, e⟩ := hr1
    rw [← OnePoint.coe_injective e]; exact hz
  have hs0 : 0 ≤ u1 / (1 - u1) := div_nonneg hu1.1 (by linarith)
  obtain ⟨q, r, hq, hqr, hr, O, E, hO, hOn, hOs, hE, hEs, hkey⟩ := pop ha hh hs0 (tm_lt h10 h0') (tm_lt (show u0 < u3 by linarith) h3) hz
  have hq0 : 0 < q := hs0.trans_lt hq
  -- the clock of the path at a capacity time
  have back : ∀ x : ℝ, 0 ≤ x → x / (1 + x) ∈ Ico (0:ℝ) 1 ∧ (x / (1 + x)) / (1 - x / (1 + x)) = x := fun x hx => by
    have h1x : (0:ℝ) < 1 + x := by linarith
    refine ⟨⟨div_nonneg hx h1x.le, (div_lt_one h1x).2 (by linarith)⟩, ?_⟩
    have : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
    rw [this]; field_simp
  have order : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x / (1 - x) < y / (1 - y) → x < 1 → y < 1 → x < y := fun x y hx hy h hx1 hy1 => by
    by_contra! h'
    rcases h'.eq_or_lt with e | h'
    · rw [e] at h; exact lt_irrefl _ h
    · exact lt_asymm h (tm_lt h' hx1)
  obtain ⟨bq, eq⟩ := back q hq0.le
  obtain ⟨br, er⟩ := back r (hq0.trans hqr).le
  have past : ∀ x : ℝ, 0 ≤ x → Past a.path (φ (x / (1 + x))) = pt '' (gm a '' Icc 0 x) := fun x hx => by
    obtain ⟨bx, ex⟩ := back x hx
    rw [N49_1Fin.past_clk hφ ⟨bx.1, bx.2.le⟩, from_image le_rfl bx.1 bx.2, zero_div, ex]
  have hqI : q / (1 + q) ∈ unitInterval := ⟨bq.1, bq.2.le⟩
  have hrI : r / (1 + r) ∈ unitInterval := ⟨br.1, br.2.le⟩
  have o1 : u1 < q / (1 + q) := order _ _ hu1.1 bq.1 (by rw [eq]; exact hq) (h10.trans h0') bq.2
  have o2 : q / (1 + q) < r / (1 + r) := order _ _ bq.1 br.1 (by rw [eq, er]; exact hqr) bq.2 br.2
  have o3 : r / (1 + r) < u3 := order _ _ br.1 (by linarith [hu0.1, hu2.1]) (by rw [er]; exact hr) br.2 h3
  refine ⟨φ (q / (1 + q)), φ (r / (1 + r)), ?_, hφ.mono hqI hrI o2.le, ?_, pt '' O, pt '' E, OnePoint.isOpenMap_coe _ hO, hOn.image _, ?_,
    hE.image OnePoint.continuous_coe, image_mono hEs, ?_⟩
  · have := hφ.mono hu1 hqI o1.le; linarith
  · have := hφ.mono hrI hu2 (by linarith); linarith
  · set D : Set ℂ := ℍp \ fwdHull a.realDriver q with hD
    have hpre : IsPreconnected D := by
      rw [hD, ← QuantumZipper.RS.image_fwdMapInv_H (real_cont ha) (real_zero ha) hq0.le]
      have hc : Convex ℝ QuantumZipper.H := convex_halfSpace_im_gt 0
      exact hc.isPreconnected.image _ (QuantumZipper.RS.differentiableOn_fwdMapInv (real_cont ha) (real_zero ha) hq0.le).continuousOn
    refine ⟨pt '' D, ?_, hpre.image _ OnePoint.continuous_coe.continuousOn, ?_, image_mono hOs⟩
    · rw [past q hq0.le, half_diff]
      refine image_mono fun z hz => ⟨hz.1, ?_⟩
      rintro ⟨x, hx, rfl⟩
      exact hz.2 (InteractingSLE.fwdHull_mono' hx.2 (N33_1Fin.visited_mem ha hz.1 hx.1 rfl))
    · have h4 : Tendsto (fun t : ℝ => pt (gm a t)) atTop (𝓝 pole) := (ha.1.2.2.2 ha.2.1).comp tendsto_real_toNNReal_atTop
      refine isClosed_closure.mem_of_tendsto h4 ?_
      filter_upwards [eventually_gt_atTop q] with x hx
      exact map_mem_closure OnePoint.continuous_coe (N33_1FinAr.late ha hq0.le hx) (mapsTo_image _ _)
  · rintro _ ⟨z, hz, rfl⟩ hzr
    rw [past r (hq0.trans hqr).le] at hzr ⊢
    rw [half_diff, ← HydroTrack.pt_image_connectedComponentIn]
    exact image_mono (hkey z hz fun h => hzr (mem_image_of_mem _ h))

/-- The property is kept by a homeomorphism which keeps the half-plane. -/
theorem Pops.map {c : Curve} {v : Sph} (h : Pops c v) {F : SphereMap} (hF : N16_1Fin.Mob F) : Pops (c.map F) (F v) := by
  obtain ⟨φ, hφ⟩ : ∃ φ, Clocked (c.map F) (F ∘ c.run) φ := clocked_fun (hF.cont.comp (N17_2Window.continuous_run _)).continuousOn
  let T : Sph ≃ₜ Sph := hF.cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF.bij)
  have hT : ∀ x, T x = F x := fun _ => rfl
  have hTh : T '' half = half := hF.half.image_eq
  intro s t hs hst ht
  have lift : ∀ x, 0 ≤ x → x ≤ 1 → ∃ u ∈ unitInterval, φ u = x := fun x h1 h2 => hφ.surj (show x ∈ unitInterval from ⟨h1, h2⟩)
  obtain ⟨u1, hu1, e1⟩ := lift ((2 * s + t) / 3) (by linarith) (by linarith)
  obtain ⟨u2, hu2, e2⟩ := lift ((s + 2 * t) / 3) (by linarith) (by linarith)
  have h12 : u1 < u2 := by
    by_contra! h'; have := hφ.mono hu2 hu1 h'; linarith
  obtain ⟨q, r, hq, hqr, hr, O, E, hO, hOn, ⟨W, w1, w2, w3, w4⟩, hE, hEs, hkey⟩ := h u1 u2 hu1.1 h12 hu2.2
  have hqI : q ∈ unitInterval := ⟨hu1.1.trans hq.le, (hqr.trans hr.le).trans hu2.2⟩
  have hrI : r ∈ unitInterval := ⟨hqI.1.trans hqr, hr.le.trans hu2.2⟩
  have past : ∀ x ∈ unitInterval, Past (c.map F) (φ x) = T '' Past c x := fun x hx => by
    rw [N49_1Fin.past_clk hφ hx, image_comp]; rfl
  have hd : ∀ A : Set Sph, half \ T '' A = T '' (half \ A) := fun A => by rw [image_sdiff T.injective, hTh]
  refine ⟨φ q, φ r, ?_, hφ.mono hqI hrI hqr, ?_, T '' O, T '' E, T.isOpenMap _ hO, hOn.image _, ⟨T '' W, ?_, w2.image _ T.continuous.continuousOn, ?_,
    image_mono w4⟩, hE.image T.continuous, ?_, ?_⟩
  · have := hφ.mono hu1 hqI hq.le; linarith
  · have := hφ.mono hrI hu2 hr.le; linarith
  · rw [past q hqI, hd]; exact image_mono w1
  · rw [← T.image_closure]; exact ⟨v, w3, rfl⟩
  · rw [← hTh]; exact image_mono hEs
  · rintro _ ⟨x, hx, rfl⟩ hxr
    rw [past r hrI] at hxr ⊢
    have hx1 : x ∉ Past c r := fun h' => hxr (mem_image_of_mem _ h')
    rw [hd, ← T.image_connectedComponentIn (show x ∈ half \ Past c r from ⟨(w1 (w4 hx)).1, hx1⟩)]
    exact image_mono (hkey x hx hx1)

theorem branch_pops {K : ℝ} {w : Word} (hK : narrow K) (hw : w.twoEnded K) {v : Sph} (hv : v ∈ frontier half) (h0 : v ≠ pt 0) :
    ∀ᵐ g ∂w.field K, Pops (targetBranch K w v g) v := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hb := two_branching hK.1 hw
  have key : ∀ {w' : Word}, w'.legal → ∀ᵐ c ∂chordal K w', Pops c pole := fun {w'} hw' => by
    filter_upwards [ae_of_frame hK hw' (p := fun c => Fresh c → Pops c pole) fun a ha hh hf => pops_of ha hh hf, chord_like hK0 hw'] with c h1 h2
    exact h1 h2.fresh
  rcases N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
  · filter_upwards [graph_ae hK0 hw.1.1 (key hw.1)] with g hg
    unfold targetBranch
    rwa [ite_eq_right h0, ite_eq_left rfl]
  · have hx : x ≠ 0 := fun h => h0 (by rw [h]; simp)
    filter_upwards [branch_ae hK.1 hb hx (key (N35_3.sums35 K w hK.1 hb x hx))] with g ⟨c, hc, e⟩
    change Pops (targetBranch K w (realPt x) g) _
    rw [e]
    exact hc.map (N33_1FinBd.mob_target hx)

end IGBlueprint.Lib.N51_3Fin
