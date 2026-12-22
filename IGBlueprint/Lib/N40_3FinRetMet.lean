import IGBlueprint.Lib.N40_3FinRetTrn
import IGBlueprint.Lib.N40_3FinRetEnd
import IGBlueprint.Lib.N40_3FinRecCnt

/-!
# Node 40.3: two rays soon after a switch

`rich_of_beg`: the exterior chart at the switch takes a rich common part of two radial paths near their start to a rich
common part of the two rays soon after the switch. `meetOld`, `meetNew`: the two pieces of the switch by dimensions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal NNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K θ₀ : ℝ} {v : List (PlaneStop × ℝ)} {T : PlaneStop}

/-- **From the disk to the plane.** -/
theorem rich_of_beg {e : PlaneRay} (he : e.generated) {s d : ℝ} {W W' : Angle} (hW : AllGen W) (hW' : AllGen W')
    (h : Beg d W W') {x y : ℝ → ℂ} (hx : ∀ u : ℝ≥0, x (s + u) = value (e.inv s (pt (radialTip W u))))
    (hy : ∀ u : ℝ≥0, y (s + u) = value (e.inv s (pt (radialTip W' u)))) {ε : ℝ} (hε : 0 < ε) :
    ¬ dimH (x '' Ioo s (s+ε) ∩ y '' Ioo s (s+ε)) ≤ ENNReal.ofReal d := by
  intro hle
  obtain ⟨n, hn⟩ := exists_lst hε
  refine h n ?_
  rw [segC_trace n hW, segC_trace n hW']
  set A := radialTip W '' Icc 0 (lst n) ∩ radialTip W' '' Icc 0 (lst n) ∩ D
  have hrd := N21_2Fin.rd he s
  have key : ∀ {V : Angle}, AllGen V → ∀ {f : ℝ → ℂ}, (∀ u : ℝ≥0, f (s + u) = value (e.inv s (pt (radialTip V u)))) →
      ∀ w ∈ radialTip V '' Icc 0 (lst n), w ∈ D → localCoord (e.inv s) w ∈ f '' Ioo s (s+ε) := by
    rintro V hV f hf w ⟨u, hu, rfl⟩ hw
    have hu0 : 0 < u := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, N23_1.radialTip_at_zero (hV.gen0 0)] at hw
      have h1 : ‖cis (V 0)‖ < 1 := by simpa [D] using hw
      rw [show cis (V 0) = Complex.exp ((V 0 : ℝ) * Complex.I) from rfl, Complex.norm_exp_ofReal_mul_I] at h1
      exact lt_irrefl _ h1
    refine ⟨s + u, ⟨by linarith [NNReal.coe_pos.2 hu0], ?_⟩, hf u⟩
    have : (u : ℝ) ≤ lst n := NNReal.coe_le_coe.2 hu.2
    linarith
  have hsub : localCoord (e.inv s) '' (A \ {0}) ⊆ x '' Ioo s (s+ε) ∩ y '' Ioo s (s+ε) := by
    rintro _ ⟨w, ⟨⟨⟨w1, w2⟩, w3⟩, -⟩, rfl⟩
    exact ⟨key hW hx w w1 w3, key hW' hy w w2 w3⟩
  have hpd : A \ {0} ⊆ (N21_3.puncDisc : Set ℂ) := fun w hw => ⟨hw.1.2, hw.2⟩
  have hback : A \ {0} = e.jCoord s '' (localCoord (e.inv s) '' (A \ {0})) := by
    rw [image_image]
    have h2 : EqOn (fun w => e.jCoord s (localCoord (e.inv s) w)) id (A \ {0}) := fun w hw =>
      N21_3.jCoord_chart hrd (hpd hw)
    rw [h2.image_eq, image_id]
  have h1 : dimH (A \ {0}) ≤ ENNReal.ofReal d := by
    rw [hback]
    refine (ExtMillerWu.dimH_image_open (N21_2Fin.isOpen_exterior he s) (N21_3.differentiableOn_jCoord hrd) ?_).trans
      ((dimH_mono hsub).trans hle)
    rintro _ ⟨w, hw, rfl⟩
    rw [← N21_3.exterior_eq hrd]
    exact ⟨w, hpd hw, rfl⟩
  calc dimH A ≤ dimH ((A \ {0}) ∪ {0}) := dimH_mono fun w hw => by
        by_cases h0 : w = 0
        · exact .inr h0
        · exact .inl ⟨hw, h0⟩
    _ = max (dimH (A \ {0})) (dimH ({0} : Set ℂ)) := dimH_union _ _
    _ ≤ ENNReal.ofReal d := max_le h1 (by rw [dimH_singleton]; exact zero_le)

/-- The positions of a run are the exponentials of its logarithm. -/
theorem ae_exp (hp : p.sector K) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ h ∂wpField p.r, ex (run u p h.rep).e.tipLog = (run u p h.rep).e.η := by
  have h3 := (n40_2_rep K p {u} hp (countable_singleton u) (by rintro _ rfl; exact hu)).2.2.1
  refine h3.mono fun h h4 => funext fun t => ?_
  have h5 := (h4 u rfl).2
  have h6 := ln_of_proper h5
  show Complex.exp ((run u p h.rep).e.tipLog t) = _
  rw [← h6.pos]
  exact (h5.2.2 t).2.1

/-- The disk pair `z.2` and the path after a turn of the state by the angle `θ' - θ` have a rich common part. -/
def BegT (F : CircleWord → DiskField → Radial) (p : Seed) (d θ θ' : ℝ) (z : St × DiskPair) : Prop :=
  Beg d z.2.1.W (F (z.1.2.2.2.2.turn (dlt p θ θ')) (shift z.2.2 ((θ' - θ) * p.σ))).W

/-- The paths after two turns have a rich common part. -/
def BegN (F : CircleWord → DiskField → Radial) (p : Seed) (d θ θ₁ θ₂ : ℝ) (z : St × DiskPair) : Prop :=
  Beg d (F (z.1.2.2.2.2.turn (dlt p θ θ₁)) (shift z.2.2 ((θ₁ - θ) * p.σ))).W
    (F (z.1.2.2.2.2.turn (dlt p θ θ₂)) (shift z.2.2 ((θ₂ - θ) * p.σ))).W

theorem measurable_pthT (hF : Choice p F) (θ θ' : ℝ) :
    Measurable fun z : St × DiskPair => (F (z.1.2.2.2.2.turn (dlt p θ θ')) (shift z.2.2 ((θ' - θ) * p.σ))).W :=
  N20_1R.measurable_W.comp (hF.1.comp ((measurable_turnW measurable_fst.snd.snd.snd.snd _).prodMk
    ((measurable_shiftD _).comp measurable_snd.snd)))

theorem nul_begT (hF : Choice p F) (hp : p.sector K) {S : List (ℝ × ℤ)} {j : ℕ} {θ θ' d : ℝ} (hs : N40_2Rep.Stage p S j θ)
    (hθ : θ' ∈ strictAngles) (hne : θ ≠ θ') (hd0 : 0 ≤ d) (hd : d < gd p.q (|θ - θ'| * p.σ)) :
    Nul3 p S j {z | ¬ BegT F p d θ θ' z} := by
  have hσ := (sigma_facts hp).1
  have hk : flowing p.q := flowing_of hp.2.2.1 (sector_q_lt hp)
  refine ⟨(((N20_1R.measurable_W.comp measurable_snd.fst).prodMk (measurable_pthT hF θ θ')) (measurableSet_beg d)).compl,
    fun y ⟨e, hy⟩ => ?_⟩
  have S₁ := hs.strict hp hy.shp hy.ord
  have S₂ := (hs.next hθ).strict hp (a := y.2.2.2.2.turn (dlt p θ θ')) (by rw [shape_turn, hy.shp]) (ordered_turn hy.ord _)
  have h1 := beg_turn hF hk (θ := θ' - θ) S₁ S₂ (mul_ne_zero (sub_ne_zero.2 hne.symm) hσ.ne') hd0
    (by rwa [abs_mul, abs_of_pos hσ, abs_sub_comm])
  rw [← (dlaw_coupling hk.1 hy.ord).2] at h1
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h1, (hF.2 _ S₁.legal).2] with x h2 h3
  rw [h3] at h2
  exact not_not.2 h2

theorem nul_begN (hF : Choice p F) (hp : p.sector K) {S : List (ℝ × ℤ)} {j : ℕ} {θ θ₁ θ₂ d : ℝ} (hs : N40_2Rep.Stage p S j θ)
    (h₁ : θ₁ ∈ strictAngles) (h₂ : θ₂ ∈ strictAngles) (hne : θ₁ ≠ θ₂) (hd0 : 0 ≤ d) (hd : d < gd p.q (|θ₁ - θ₂| * p.σ)) :
    Nul3 p S j {z | ¬ BegN F p d θ θ₁ θ₂ z} := by
  have hσ := (sigma_facts hp).1
  have hk : flowing p.q := flowing_of hp.2.2.1 (sector_q_lt hp)
  refine ⟨(((measurable_pthT hF θ θ₁).prodMk (measurable_pthT hF θ θ₂)) (measurableSet_beg d)).compl,
    fun y ⟨e, hy⟩ => ?_⟩
  have S₁ := (hs.next h₁).strict hp (a := y.2.2.2.2.turn (dlt p θ θ₁)) (by rw [shape_turn, hy.shp]) (ordered_turn hy.ord _)
  have S₂ := (hs.next h₂).strict hp (a := y.2.2.2.2.turn (dlt p θ θ₂)) (by rw [shape_turn, hy.shp]) (ordered_turn hy.ord _)
  have h1 := beg_two hF hk (θ₁ := θ₁ - θ) (θ₂ := θ₂ - θ) (hs.strict hp hy.shp hy.ord) S₁ S₂
    (by rw [sub_sub_sub_cancel_right]; exact mul_ne_zero (sub_ne_zero.2 hne.symm) hσ.ne') hd0
    (by rwa [sub_sub_sub_cancel_right, abs_mul, abs_of_pos hσ, abs_sub_comm])
  rw [← (dlaw_coupling hk.1 hy.ord).2] at h1
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h1] with x h2
  exact not_not.2 h2

/-- The ray after the change, in the chart at the change. -/
theorem after_change {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ θ' s : ℝ} {c : HeldRay} {X X' : St × DiskField}
    {v' : ℝ≥0} (hs : N40_2Rep.Stage p S j θ) (h : Inv F p g S j θ c X) (hv : X.1.2.2.1 + v' = s)
    (h1 : X'.1 = nxt S j (dlt p θ θ') θ X.1 (rd F X) v')
    (h' : Inv F p g (turnS S (dlt p θ θ')) (j + 1) θ' (changeF F c p g s θ') X') :
    AllGen (rd F X').W ∧ ∀ u : ℝ≥0, (changeF F c p g s θ').e.η (s + u) = value (c.e.inv s (pt (radialTip (rd F X').W u))) := by
  have e1 : X'.1.2.2.1 = s := by rw [h1]; exact hv
  have h2 := (Held.same (h.held_next hs h1) h'.held).inv le_rfl
  rw [e1] at h2
  refine ⟨h'.ok.frm.reg.nice.gen, fun u => ?_⟩
  conv_lhs => rw [← h'.ext]
  rw [← h2, ← e1]
  show (if _ then _ else _) = _
  rw [ite_eq_right (by linarith [u.coe_nonneg]), add_sub_cancel_left, Real.toNNReal_coe]

/-- The old ray after the time `s`, in the chart at `s`. -/
theorem after_old {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ s : ℝ} {c : HeldRay} {X : St × DiskField}
    {v' : ℝ≥0} (hs : N40_2Rep.Stage p S j θ) (h : Inv F p g S j θ c X) (hv : X.1.2.2.1 + v' = s) :
    AllGen (ctD p v' (rd F X, X.2)).1.W ∧
      ∀ u : ℝ≥0, c.e.η (s + u) = value (c.e.inv s (pt (radialTip (ctD p v' (rd F X, X.2)).1.W u))) := by
  have hr : radC (rd F X) = rd F X := radC_of_mem h.ok.frm.reg.cont
  have hc := Inv.cnt h hs v' (Inv.later h hs v')
  rw [hv] at hc
  refine ⟨?_, fun u => ?_⟩
  · show AllGen ((radC (rd F X)).rest v').W
    rw [hr]; exact N28_1Fin.allGen_shift h.ok.frm.reg.nice.gen v'
  · have h2 := (N28_1Fin.step_at h.held.gen s u).2.1
    have h3 := hc.tip u
    show _ = value (c.e.inv s (pt ((ctD p v' (rd F X, X.2)).1.tip u)))
    rw [h3, h2]; rfl

/-- **The old ray and the switched ray** meet in a large set soon after the switch. -/
theorem meetOld : MeetOld := by
  intro K p θ₀ v T θ d hp hu
  obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu
  have hq : 0 < p.q := hp.2.2.1.1
  set F : CircleWord → DiskField → Radial := fun a h => jointDisk p.q p.b ((p.C,a),h)
  have hF : Choice p F := choice_jointDisk hq
  by_cases hd0 : 0 ≤ d
  swap; · exact ae_of_all _ fun h _ _ _ _ h0 => absurd h0 hd0
  classical
  have h1 := stop_data hp hF hv0 hT (Θ := {θ}) (countable_singleton θ) (singleton_subset_iff.2 hθ)
    (M := fun S j θ₁ => if θ₁ ≠ θ ∧ d < gd p.q (|θ₁ - θ| * p.σ) then {z | ¬ BegT F p d θ₁ θ z} else ∅) (fun S j θ₁ hs => by
      split_ifs with h
      · exact nul_begT hF hp hs hθ h.1 hd0 h.2
      · exact ⟨.empty, fun _ _ => ae_of_all _ fun _ h => h⟩)
  filter_upwards [h1, ae_exp hp hv0, ae_exp hp hu] with h h1 h2 h3
  intro c hd s hs hne _ hlt ε hε
  obtain ⟨S, j, θ₁, X, v', hst, hI, hv, hM, hn⟩ := h1 hd s hs
  obtain ⟨X', e1, e2, hI'⟩ := hn θ rfl
  have ha : c.angle = θ₁ := hI.angle
  rw [ha] at hne hlt
  rw [ite_eq_left ⟨hne, hlt⟩] at hM
  have hB : BegT F p d θ₁ θ _ := not_not.1 hM
  obtain ⟨a1, a2⟩ := after_old hst hI hv
  obtain ⟨b1, b2⟩ := after_change hst hI hv e1 hI'
  have e3 : (run (snoc θ₀ v T θ) p h.rep) = changeF F (runF F ⟨θ₀, v⟩ p h.rep) p h.rep s θ := by
    rw [run_snoc, step_some hd hs]; rfl
  rw [h2, h3, e3]
  refine rich_of_beg hI.held.gen a1 b1 ?_ a2 b2 hε
  have hr : radC (rd F X) = rd F X := radC_of_mem hI.ok.frm.reg.cont
  have e4 : rd F X' = F ((ctS S j v' X.1 (rd F X)).2.2.2.2.turn (dlt p θ₁ θ))
      (shift (ctD p v' (rd F X, X.2)).2 ((θ - θ₁) * p.σ)) := by
    show F X'.1.2.2.2.2 X'.2 = _
    rw [e1, e2]
    show _ = F _ (shift ((radC (rd F X)).rechart p.a p.σ p.b v' X.2) _)
    rw [hr]; rfl
  rw [e4]; exact hB

/-- **Two switched rays** with different angles meet in a large set soon after the switch. -/
theorem meetNew : MeetNew := by
  intro K p θ₀ v T θ θ' d hp hu hu' hne hd0 hlt
  obtain ⟨hv0, hT, hθ⟩ := snoc_valid.1 hu
  obtain ⟨-, -, hθ'⟩ := snoc_valid.1 hu'
  have hq : 0 < p.q := hp.2.2.1.1
  set F : CircleWord → DiskField → Radial := fun a h => jointDisk p.q p.b ((p.C,a),h)
  have hF : Choice p F := choice_jointDisk hq
  have h1 := stop_data hp hF hv0 hT (Θ := {θ, θ'}) (countable_insert.2 (countable_singleton _))
    (insert_subset hθ (singleton_subset_iff.2 hθ'))
    (M := fun S j θ₁ => {z | ¬ BegN F p d θ₁ θ θ' z}) (fun S j θ₁ hs => nul_begN hF hp hs hθ hθ' hne hd0 hlt)
  filter_upwards [h1, ae_exp hp hu, ae_exp hp hu'] with h h1 h2 h3
  intro c hd s hs ε hε
  obtain ⟨S, j, θ₁, X, v', hst, hI, hv, hM, hn⟩ := h1 hd s hs
  have hB : BegN F p d θ₁ θ θ' _ := not_not.1 hM
  have hr : radC (rd F X) = rd F X := radC_of_mem hI.ok.frm.reg.cont
  have e3 (φ : ℝ) : run (snoc θ₀ v T φ) p h.rep = changeF F (runF F ⟨θ₀, v⟩ p h.rep) p h.rep s φ := by
    rw [run_snoc, step_some hd hs]; rfl
  have e4 (φ : ℝ) {X' : St × DiskField} (e1 : X'.1 = nxt S j (dlt p θ₁ φ) θ₁ X.1 (rd F X) v')
      (e2 : X'.2 = shift ((rd F X).rechart p.a p.σ p.b v' X.2) ((φ - θ₁) * p.σ)) :
      rd F X' = F ((ctS S j v' X.1 (rd F X)).2.2.2.2.turn (dlt p θ₁ φ))
      (shift (ctD p v' (rd F X, X.2)).2 ((φ - θ₁) * p.σ)) := by
    show F X'.1.2.2.2.2 X'.2 = _
    rw [e1, e2]
    show _ = F _ (shift ((radC (rd F X)).rechart p.a p.σ p.b v' X.2) _)
    rw [hr]; rfl
  obtain ⟨X₁, c1, c2, I₁⟩ := hn θ (.inl rfl)
  obtain ⟨X₂, d1, d2, I₂⟩ := hn θ' (.inr rfl)
  obtain ⟨a1, a2⟩ := after_change hst hI hv c1 I₁
  obtain ⟨b1, b2⟩ := after_change hst hI hv d1 I₂
  rw [h2, h3, e3, e3]
  refine rich_of_beg hI.held.gen a1 b1 ?_ a2 b2 hε
  rw [e4 θ c1 c2, e4 θ' d1 d2]; exact hB

end IGBlueprint.Lib.N40_3Fin
