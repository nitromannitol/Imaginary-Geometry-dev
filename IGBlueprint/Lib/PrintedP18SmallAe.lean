import IGBlueprint.Lib.PrintedP18Follow

/-!
# IG IV, Theorem 1.8: what the small travel disks use, almost surely

* `LineFollowed`: in the windows made of finitely many rational disks the line up to the exit from a
  level is the flow line of the field, and the flow lines of small travel disks follow it. It holds
  almost surely for all lines, levels and windows (`ae_lineFollowed`), a step of `free_tip_whole`.
* `ray_not_const`, `ini_moves`: a line is constant on no time interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_4Fin
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.PrintedIV1_8 IGBlueprint.Lib

variable {n m : ℕ} {Ω : Type} {d : Survey n}

/-- The line `i` near `t`, between the times `s` and `t'`, is a piece of a flow line of a travel
disk with rational data whose outer disk lies in `G`. -/
def followsSmall (r : SurveyRun d m Ω) (x : Ω) (i : Fin n) (G : Set ℂ) (s t t' : ℝ) : Prop :=
  let V := around d.b.U (d.z i)
  ∃ (D : TravelDisk) (w : ℂ) (a b c c' : ℝ),
    0 < D.r ∧ ratPoint D.z ∧ (∃ q : ℚ, D.r = q) ∧ insideCompactly D.outer d.b.U ∧
    points D.outer ⊆ G ∧ ratPoint w ∧ w ∈ points D.inside ∧ s < a ∧ a < t ∧ t < b ∧ b < t' ∧
    (∀ v ∈ Icc a b, Ray.live V (r.γ x i) v ∧ r.position x i v ∈ points D.inside) ∧
    0 < c ∧ c < c' ∧ c' < 1 ∧
    let g := moveField (around D.collar w) w (d.θ i * d.p.σ) (r.field x)
    let f := D.graph d.p.q w (reduceField (Seed.flow d.p.q 0 0).r g)
    ((Ray.atClock V (r.γ x i) b).portion a b).map (translate (d.z i)) =
      (f.map (translate w)).part c c'

/-- The line in the window of the rational disks `S`, up to the exit from the level `nn`. -/
def LineFollowed {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) (r : SurveyRun d m Ω) (x : Ω)
    (i : Fin n) (nn : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  let V := exhauster (around d.b.U (d.z i)) nn
  let O := around (N28_4Fin.cw S) (d.z i)
  Pr V O → insideCompactly (N28_4Fin.cw S) d.b.U → (points (N28_4Fin.cw S)).Nonempty →
  PrintedIV1_8.Followed hk hG (d.θ i * (sd k).σ) V O (d.z i) (pf k (N28_4Fin.cw S) (r.h x)) ∧
  lg hk hG V O (reduceField (sd k).r (moveField O (d.z i) (d.θ i * (sd k).σ) (r.h x))) =
    (Ray.stop (around d.b.U (d.z i)) V (r.γ x i)).exitPath V

variable [MeasurableSpace Ω]

/-- Almost surely every line is followed in all these windows. -/
theorem ae_lineFollowed (P : Measure Ω) (r : SurveyRun d m Ω) (hr : r.legal P) (ho : d.ordinary) :
    ∃ (k : ℝ) (_ : d.p = sd k) (hk : flowing k) (hG : PlaneGraph (sd k)),
      ∀ᵐ x ∂P, ∀ (i : Fin n) (nn : ℕ) (S : Finset (ℕ × ℕ)), LineFollowed hk hG r x i nn S := by
  obtain ⟨k, hp⟩ : ∃ k, d.p = sd k := ⟨_, ho⟩
  have hs := hr.1
  have hk : flowing k := by
    have h1 := hs.1
    have h2 := hs.2.1
    rw [hp] at h1 h2
    exact ⟨h1.1, h2⟩
  have hf := hs.2.2.2
  have hbf : d.b.fits (sd k) := hp ▸ hf.1
  have hlaw := hf.2.2.1
  have hgr := IGBlueprint.n28_3 k 0 0 hk (by linarith [chi_pos' hk])
  have hG : PlaneGraph (sd k) := hgr.2.2.1
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  obtain ⟨F, hF⟩ := (graph28_3 frozen27_5 h28 hk).2.1
  refine ⟨k, hp, hk, hG, ?_⟩
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun nn => ae_all_iff.2 fun S => ?_
  unfold LineFollowed
  dsimp only
  set V := exhauster (around d.b.U (d.z i)) nn with hV
  set O := around (N28_4Fin.cw S) (d.z i) with hO
  by_cases h : Pr V O ∧ insideCompactly (N28_4Fin.cw S) d.b.U ∧ (points (N28_4Fin.cw S)).Nonempty
  swap
  · exact Eventually.of_forall fun x h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim
  obtain ⟨hP, hN, hne⟩ := h
  have hW : ∀ w ∈ points O, w + d.z i ∈ points (N28_4Fin.cw S) := fun w hw => mem_around.1 hw
  have h1 := ae_follow_bg hk hG hF h28 (d.θ i) hbf hP hW hne hN
  have h2 : ∀ᵐ x ∂P, PrintedIV1_8.Followed hk hG (d.θ i * (sd k).σ) V O (d.z i)
      (pf k (N28_4Fin.cw S) (r.h x)) :=
    ae_of_ae_map (p := fun h => PrintedIV1_8.Followed hk hG (d.θ i * (sd k).σ) V O (d.z i)
      (pf k (N28_4Fin.cw S) h)) hlaw.1 (by rw [hlaw.2]; exact h1)
  have hsample : RaySample d.b (sd k) P (d.z i) (d.θ i) r.h (fun x => r.γ x i) := hp ▸ hf.2.2.2.1 i
  obtain ⟨R, hR0, hR⟩ := hP.2.2.2.2.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hW' : properData (IGBlueprint.ballWin (0 : ℂ) R) fun _ => 0 := by
    obtain ⟨hgr', htop, hcon⟩ := IGBlueprint.Lib.N28_2Fin.disc_facts (q := (0 : ℂ)) hR0
    refine ⟨hgr', hcon, ?_, htop, fun y _ => InnerProductSpace.harmonicAt_const 0⟩
    rw [points_win_ball]
    exact Metric.mem_ball_self hR0
  have hOW : insideCompactly O (IGBlueprint.ballWin (0 : ℂ) R) := by
    refine ⟨hP.2.2.2.2, ?_⟩
    rw [points_win_ball]
    exact hR
  have hOA : insideCompactly O (around d.b.U (d.z i)) := by
    refine ⟨hP.2.2.2.2, fun w hw => mem_around.2 (hN.2 ?_)⟩
    exact map_mem_closure (f := fun w : ℂ => w + d.z i) (by fun_prop) hw hW
  have h3 := IGBlueprint.Lib.N30_4Fin.ae_sample_read hk hbf hsample hP hW' hOW
    (spc_lg hk hG hP hW' hOW) hOA
  filter_upwards [h2, h3] with x a b
  exact fun _ _ _ => ⟨a, b⟩

/-- A window which is connected and has compact closure keeps this when it is moved. -/
theorem around_facts {N : Window} (z : ℂ) (hc : IsConnected (points N))
    (hk : IsCompact (closure (points N))) :
    IsConnected (points (around N z)) ∧ IsCompact (closure (points (around N z))) := by
  have hm : Continuous fun w : ℂ => w - z := continuous_id.sub continuous_const
  have e : points (around N z) = (fun w => w - z) '' points N := by
    ext w
    rw [mem_around]
    exact ⟨fun h => ⟨_, h, add_sub_cancel_right w z⟩,
      fun ⟨y, hy, hyw⟩ => by rw [← hyw, sub_add_cancel]; exact hy⟩
  rw [e]
  exact ⟨hc.image _ hm.continuousOn, (hk.image hm).of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) (hk.image hm).isClosed)⟩

/-- A line is constant on no time interval. -/
theorem ray_not_const {p : Seed} {A : Window} {γ : Ray} (hrg : Rg p A γ) {N : ℕ} {v1 v2 : ℝ}
    (h12 : v1 < v2) (l2 : v2 ≤ Ray.endTime A γ N) :
    ¬ ∀ v ∈ Icc v1 v2, (γ N).η v = (γ N).η v1 := by
  intro hcon
  have hread : ∀ (N : ℕ) (v : ℝ), v ≤ Ray.endTime A γ N → (Ray.atClock A γ v).η v = (γ N).η v :=
    fun N v hv => ((N28_2Fin.walks_of_rg hrg).read hv).2
  have hlive' : ∀ (N : ℕ) (v : ℝ), v ≤ Ray.endTime A γ N → Ray.live A γ v := fun N v hv => ⟨N, hv⟩
  have l1 : v1 ≤ Ray.endTime A γ N := h12.le.trans l2
  have himg : ∀ v ≤ Ray.endTime A γ N, (Ray.atClock A γ v).η '' Iic v = (γ N).η '' Iic v :=
    fun v hv => image_congr fun u hu => (past_eq hrg hu (hlive' N v hv)).trans
      (hread N u (le_trans hu hv))
  have htr : (Ray.atClock A γ v2).trace v2 = (Ray.atClock A γ v1).trace v1 := by
    show insert 0 ((Ray.atClock A γ v2).η '' Iic v2) = insert 0 ((Ray.atClock A γ v1).η '' Iic v1)
    rw [himg v2 l2, himg v1 l1]
    congr 1
    refine Subset.antisymm ?_ (image_mono (Iic_subset_Iic.2 h12.le))
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total u v1 with h | h
    · exact ⟨u, h, rfl⟩
    · exact ⟨v1, self_mem_Iic, (hcon u ⟨h, hu⟩).symm⟩
  have d1 := disk_of_rg hrg (hlive' N v1 l1)
  have d2 := disk_of_rg hrg (hlive' N v2 l2)
  rw [htr] at d2
  have h0 : (0 : ℂ) ∈ (Ray.atClock A γ v1).trace v1 := mem_insert _ _
  exact h12.ne (N26_1.reciprocalDisk_time_unique h0 d1 d2)

/-- The path of a line from its start, read on the unit interval, is constant on no interval. -/
theorem ini_moves {η : ℝ → ℂ} {z : ℂ} {T : ℝ} (cY : Continuous (ini z (fun v => η v + z) T))
    (hnc : ∀ v1 v2 : ℝ, v1 < v2 → v2 ≤ T → ¬ ∀ v ∈ Icc v1 v2, η v = η v1) :
    ∀ a b : unitInterval, a < b → ∃ q ∈ Icc a b,
      N27_3Fin.arcRaw (ini z (fun v => η v + z) T) 0 1 zero_le_one cY.continuousOn q ≠
        N27_3Fin.arcRaw (ini z (fun v => η v + z) T) 0 1 zero_le_one cY.continuousOn a := by
  set Y := ini z (fun v => η v + z) T with hYd
  intro a b hab
  by_contra hcon
  push Not at hcon
  have hab' : (a : ℝ) < b := hab
  have ha0 : 0 ≤ (a : ℝ) := a.2.1
  set q0 : ℝ := ((a : ℝ) + b) / 2 with hq0d
  have hq00 : 0 < q0 := by rw [hq0d]; linarith
  have hq0b : q0 < b := by rw [hq0d]; linarith
  have haq0 : (a : ℝ) < q0 := by rw [hq0d]; linarith
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have hb0 : 0 < (b : ℝ) := hq00.trans hq0b
  have hval : ∀ q : ℝ, (a : ℝ) ≤ q → q ≤ b → Y q = Y a := by
    intro q h1 h2
    have h3 := hcon ⟨q, ha0.trans h1, h2.trans hb1⟩ ⟨h1, h2⟩
    have h4 : pt (Y (0 + (1 - 0) * q)) = pt (Y (0 + (1 - 0) * (a : ℝ))) := h3
    rw [sub_zero, one_mul, one_mul, zero_add, zero_add] at h4
    exact OnePoint.coe_injective h4
  have hY : ∀ v ∈ Icc (T + Real.log q0) (T + Real.log b), η v + z = Y a := by
    intro v hv
    have h1 : q0 ≤ Real.exp (v - T) := by
      rw [← Real.exp_log hq00]; exact Real.exp_le_exp.2 (by linarith [hv.1])
    have h2 : Real.exp (v - T) ≤ b := by
      conv_rhs => rw [← Real.exp_log hb0]
      exact Real.exp_le_exp.2 (by linarith [hv.2])
    rw [← hval _ (haq0.le.trans h1) h2, hYd, ini_pos (Real.exp_pos _), Real.log_exp,
      add_sub_cancel]
  have hlog : Real.log q0 < Real.log b := Real.log_lt_log hq00 hq0b
  have hbT : T + Real.log b ≤ T := by linarith [Real.log_nonpos hb0.le hb1]
  refine hnc (T + Real.log q0) (T + Real.log b) (by linarith) hbT fun v hv => ?_
  exact add_right_cancel ((hY v hv).trans (hY _ (left_mem_Icc.2 (by linarith))).symm)

end IGBlueprint.PrintedIV
