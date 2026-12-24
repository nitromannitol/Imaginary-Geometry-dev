import IGBlueprint.Lib.N11_4SdpRvs

/-!
# Node 11.4, `CompareStep`: the block is away from the end

`block_far`: as in `N11_4RdpEnd`, for a `Spot`: the block does not come beyond the level `nL`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Sdp.Rr

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_3Fin (I0 I1)

open IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.Lib.N11_4Wlk (Fit)

variable {J : Junction} {n r₀ : ℝ} {K₁ U₀ S : Set Sph}

/-- **The block does not come near the end.** -/
theorem block_far (hs : Spot J n) (D : FreeDomain J r₀ K₁ U₀ S) {p : Sph} (hp : p ∈ K₁) : p ∉ J.e.near (n * J.L) := by
  intro hn
  have hL := hs.fit.pos
  have h8 : 8 * J.L ≤ n * J.L := mul_le_mul_of_nonneg_right hs.low hL.le
  have hW : p ∈ Win J := N11_4Rot.near_sub J.e (by linarith) hn
  have hh : p ∈ half := by_contra fun k => D.low ⟨hp, k⟩ hW
  have hbox := hs.fit.box
  -- a crossing and its route
  obtain ⟨x₀, hx⟩ := hs.full
  obtain ⟨ρ, hR, hρS, hfol⟩ := routeS hs D hx
  change (J.A.mid J.i).broad.follows ρ at hfol
  have hcl : ρ.trace ⊆ closure half := hρS.trans D.hull_half
  obtain ⟨bl, hbl, hb⟩ := hfol
  have hb01 := div_mem hbl
  set T := (J.A.mid J.i).broad with hT
  have hn2 : 2 ≤ T.n := hs.two
  have hlast : J.e.near (n * J.L) ⊆ T.patch (T.n - 1) := hs.last
  obtain ⟨G, G1, G2, G3, G4⟩ := ray_to J.e hn hh
  -- the route, then the way to the point
  set F : ℝ → Sph := fun u => if u ≤ 1 / 2 then ρ.run (2 * u) else G (2 * u - 1) with hF
  have e1 : ρ.run 1 = J.e.turn (pt 0) := hR.finish
  have hFc : ContinuousOn F (Icc 0 1) := by
    have h1 : ContinuousOn (fun u : ℝ => ρ.run (2 * u)) (Icc 0 (1 / 2)) :=
      (N11_3Fin.run_cont ρ).comp (by fun_prop) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 : ContinuousOn (fun u : ℝ => G (2 * u - 1)) (Icc (1 / 2) 1) :=
      G1.comp (by fun_prop) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h3 : Icc (0:ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [h3]
    refine (h1.congr fun u hu => ite_eq_left hu.2).union_of_isClosed (h2.congr fun u hu => ?_) isClosed_Icc isClosed_Icc
    rcases hu.1.eq_or_lt with h | h
    · show (if u ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_left h.symm.le, ← h, show (2:ℝ) * (1 / 2) = 1 by norm_num, e1, ← G2]
      show G 0 = G (2 * (1 / 2) - 1)
      congr 1; norm_num
    · exact ite_eq_right (not_le.2 h)
  set cl : ℕ → ℝ := fun i => if i = T.n then 1 else bl i / 2 with hcldef
  have hdiv : T.division cl := by
    refine ⟨?_, ite_eq_left rfl, fun i hi => ?_⟩
    · show (if 0 = T.n then _ else _) = _
      rw [ite_eq_right (by omega), hbl.1, zero_div]
    · show (if i = T.n then _ else _) ≤ if i + 1 = T.n then _ else _
      rw [ite_eq_right (by omega)]
      split_ifs
      · linarith [(hb01 i hi.le).2]
      · linarith [hbl.2.2 i hi]
  have hrun : ∀ i < T.n, ∀ w ∈ Icc (bl i) (bl (i + 1)), ρ.run w ∈ T.patch i := fun i hi w hw => hb i hi (by
    rw [N15_1.trace_part ρ (hb01 i hi.le).1 (hbl.2.2 i hi) (hb01 (i + 1) hi).2]
    exact mem_image_of_mem _ hw)
  have hpc : ∀ i < T.n, ∀ u ∈ Icc (cl i) (cl (i + 1)), F u ∈ T.patch i := by
    intro i hi u hu
    change u ∈ Icc (if i = T.n then _ else _) (if i + 1 = T.n then _ else _) at hu
    rw [ite_eq_right (by omega)] at hu
    by_cases h : u ≤ 1 / 2
    · have e : F u = ρ.run (2 * u) := ite_eq_left h
      rw [e]
      refine hrun i hi _ ⟨by linarith [hu.1], ?_⟩
      by_cases hi2 : i + 1 = T.n
      · rw [hi2, hbl.2.1]; linarith
      · rw [ite_eq_right hi2] at hu; linarith [hu.2]
    · have e : F u = G (2 * u - 1) := ite_eq_right h
      have hi2 : i + 1 = T.n := by
        by_contra hi2
        rw [ite_eq_right hi2] at hu
        exact h (by linarith [hu.2, (hb01 (i + 1) hi).2])
      rw [ite_eq_left hi2] at hu
      rw [e, show i = T.n - 1 by omega]
      exact hlast (G4 _ ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩).1
  have hfin := follows_pieces hFc hdiv hpc
  obtain ⟨φ, -, -, h3, h4, -, -, h6⟩ := N11_1FinFin.clock_exists hFc
  have htr : (Curve.ofFun F).trace = F '' Icc 0 1 := N5_2.trace_ofFun hFc
  have hS : (Curve.ofFun F).trace ⊆ S := by
    refine D.outer _ ?_ ?_ ?_
    · have e : (J.mid J.i).outer = T := hbox.outer
      show (J.mid J.i).outer.follows _
      rw [e]; exact hfin
    · have h7 : (Curve.ofFun F).start = ρ.start := by
        have h8 := h6 0 I0
        rw [h4] at h8
        refine (h8 : (Curve.ofFun F).start = F 0).trans ?_
        show (if (0:ℝ) ≤ 1 / 2 then _ else _) = _
        rw [ite_eq_left (by norm_num), mul_zero]; rfl
      rw [h7, hR.start]
      exact (hbox.valid.2.2.2.2.2.2.2.1 _ hx).2.1
    · rw [htr]
      rintro _ ⟨u, hu, rfl⟩
      by_cases h : u ≤ 1 / 2
      · rw [show F u = ρ.run (2 * u) from ite_eq_left h]
        exact hcl ⟨_, ⟨by linarith [hu.1], by linarith⟩, rfl⟩
      · rw [show F u = G (2 * u - 1) from ite_eq_right h]
        exact (G4 _ ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩).2
  refine disjoint_left.1 D.hull_off (hS (htr ▸ ⟨1, I1, ?_⟩)) hp
  show (if (1:ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right (by norm_num), show (2:ℝ) * 1 - 1 = 1 by norm_num, G3]

end IGBlueprint.Lib.N11_4Sdp.Rr
