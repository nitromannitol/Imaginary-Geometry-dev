import IGBlueprint.Lib.N11_4RdpRvs
import IGBlueprint.Lib.N11_4RdpBnk

/-!
# Node 11.4, `RearStep`: the block is away from the end

`follows_pieces`: a path whose pieces lie in the patches of a tube follows it. `block_far`: the block `K₁` does not come beyond the level
`8L`, since a route of the outer tube can visit every point there, and all routes lie in the hull `S`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4FrW IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_3Fin (I0 I1)

theorem follows_pieces {T : Tube} {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) {al : ℕ → ℝ} (h : T.division al)
    (hp : ∀ i < T.n, ∀ u ∈ Icc (al i) (al (i + 1)), F u ∈ T.patch i) : T.follows (Curve.ofFun F) := by
  obtain ⟨φ, h1, h2, h3, h4, h5, -, h6⟩ := N11_1FinFin.clock_exists hF
  have h01 := div_mem h
  refine ⟨fun i => φ (al i), ⟨?_, ?_, fun i hi => h1 (h01 i hi.le) (h01 (i + 1) hi) (h.2.2 i hi)⟩, fun i hi => ?_⟩
  · show φ (al 0) = 0
    rw [h.1, h4]
  · show φ (al T.n) = 1
    rw [h.2.1, h5]
  · have hle := h.2.2 i hi
    have m0 := h01 i hi.le
    have m1 := h01 (i + 1) hi
    rw [N15_1.trace_part _ (h3 m0).1 (h1 m0 m1 hle) (h3 m1).2]
    rintro _ ⟨w, hw, rfl⟩
    have hsub : Icc (al i) (al (i + 1)) ⊆ Icc 0 1 := Icc_subset_Icc m0.1 m1.2
    obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hle (h2.mono hsub) hw
    rw [h6 v (hsub hv)]
    exact hp i hi v hv

/-- A point beyond a level is joined to the end there, in the half plane. -/
theorem ray_to (e : End) {d : ℝ} {p : Sph} (hp : p ∈ e.near d) (hh : p ∈ half) :
    ∃ G : ℝ → Sph, ContinuousOn G (Icc 0 1) ∧ G 0 = e.turn (pt 0) ∧ G 1 = p ∧ ∀ u ∈ Icc (0:ℝ) 1, G u ∈ e.near d ∩ closure half := by
  rw [near_eq_preimage] at hp ⊢
  obtain ⟨z, hz, hzp⟩ := hp
  have hzp' : e.turn p = pt z := hzp.symm
  have hz0 : 0 < z.im := by
    have h1 : e.turn p ∈ half := (turn_mem_half e p).2 hh
    rw [hzp'] at h1
    exact N17_2Chart.mem_half.1 h1
  refine ⟨fun u => e.turn (pt ((u : ℂ) * z)), ?_, ?_, ?_, fun u hu => ⟨⟨(u : ℂ) * z, ?_, ?_⟩, ?_⟩⟩
  · exact (N11_4Rfl.turn_cont e).comp_continuousOn (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun u : ℝ => (u : ℂ) * z)).continuousOn
  · show e.turn (pt (((0:ℝ) : ℂ) * z)) = _
    rw [ofReal_zero, zero_mul]
  · show e.turn (pt (((1:ℝ) : ℂ) * z)) = _
    rw [ofReal_one, one_mul, ← hzp', N11_4Rch.turn_turn]
  · rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt hz
  · exact (N11_4Rch.turn_turn e _).symm
  · refine N11_4FrC.turn_cl e (StrongMarkov.pt_mem_closure_half' ?_)
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    exact mul_nonneg hu.1 hz0.le

variable {J : Junction} {r₀ : ℝ} {K₁ U₀ S : Set Sph}

/-- **The block does not come near the end.** -/
theorem block_far (hs : R11w.Rom.Site J .redraw) (D : FreeDomain J r₀ K₁ U₀ S) {p : Sph} (hp : p ∈ K₁) : p ∉ J.e.near (8 * J.L) := by
  intro hn
  have hL := hs.ok.pos
  have hW : p ∈ Win J := N11_4Rot.near_sub J.e (by linarith) hn
  have hh : p ∈ half := by_contra fun k => D.low ⟨hp, k⟩ hW
  have hbox := hs.ok.models.midBox J.i
  -- a crossing and its route
  obtain ⟨c, hc1, hc2, hc3⟩ := hs.mid
  have hx := hbox.crossing c hc1 hc2 hc3
  obtain ⟨ρ, hR, hρS⟩ := rear_route hs.ok D hs.edge hx
  have hcl : ρ.trace ⊆ closure half := hρS.trans D.hull_half
  obtain ⟨al, hal, hpat⟩ := hR.room
  have h01 := div_mem hal
  have hfol : (J.A.mid J.i).longer.follows ρ := by
    refine ⟨al, hal, fun i hi z hz => hpat i hi z hz ⟨?_, hcl ?_⟩⟩
    · show sdist z z < J.δ
      rw [CurveBorel.sdist_self]; exact hs.ok.models.pos
    · have h3 : (ρ.part (al i) (al (i + 1))).trace = ρ.run '' uIcc (al i) (al (i + 1)) :=
        N11_3Fin.seg_trace (N11_3Fin.run_cont ρ) (h01 i hi.le) (h01 (i + 1) hi)
      rw [h3] at hz
      obtain ⟨w, hw, e⟩ := hz
      exact ⟨w, ordConnected_Icc.uIcc_subset (h01 i hi.le) (h01 (i + 1) hi) hw, e⟩
  obtain ⟨bl, hbl, hb⟩ := hs.ok.models.narrower J.i ρ hfol
  have hb01 := div_mem hbl
  set T := (J.A.mid J.i).broad with hT
  obtain ⟨t1, t2, -, -⟩ := R11w.Rom.site_tube hs
  have hn2 : 2 ≤ T.n := t1
  have hlast : J.e.near (8 * J.L) ⊆ T.patch (T.n - 1) := t2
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

end IGBlueprint.Lib.N11_4Rdp
