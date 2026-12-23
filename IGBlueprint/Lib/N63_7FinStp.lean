import IGBlueprint.Lib.N63_7FinCur

/-!
# Node 63.7: the parts up to the exit from a half-disk

`stop_chart`: the part up to the exit is carried by a chart which is known on the window. `stop_bank`: the bank and the bank after the cut agree up to
the exit from the half-disk of radius `R`, when the separating point is outside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Rm)
open IGBlueprint.Lib.N57_2Fin (Stp Is Rcut liftC)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **The part up to the exit in two charts.** -/
theorem stop_chart {E F : SharedEnd} {O : Region} (rE : Rm E O) (rF : Rm F O) {Φ : SphereMap} (hΦ : ContinuousOn Φ (closure half))
    (hm : MapsTo Φ (closure half) (closure half)) (hc : ∀ x ∈ EndChart.base 2, Φ (F.place x) = E.place x)
    (hr : ∀ q ∈ closure half, Φ q ∈ E.room O → q ∈ F.room O) {A A' : Curve} (hA : A.trace ⊆ closure half) (hA' : A'.trace ⊆ closure half)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (h : A.part 0 a = (A'.part 0 b).map Φ) (ha' : A.run a ∉ E.room O)
    (hb' : Φ (A'.run b) ∉ E.room O) (hs : A'.start ∈ F.room O) : E.stop O A = F.stop O A' := by
  have hiff : ∀ q ∈ closure half, q ∈ closure half \ F.room O ↔ Φ q ∈ closure half \ E.room O := fun q hq => by
    refine ⟨fun h1 => ⟨hm hq, fun h2 => h1.2 (hr q hq h2)⟩, fun h1 => ⟨hq, fun h2 => h1.2 ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := h2
    exact ⟨x, hx, (hc x hx.2).symm⟩
  have hrun : ∀ {c : Curve}, c.trace ⊆ closure half → ∀ {t : ℝ}, t ∈ Icc (0:ℝ) 1 → c.run t ∈ closure half := fun h1 t ht => h1 ⟨t, ht, rfl⟩
  have e1 := through_begin rE.closed ha (⟨hrun hA ha, ha'⟩ : A.run a ∈ closure half \ E.room O)
  have e2 := through_begin rF.closed hb ((hiff _ (hrun hA' hb)).2 ⟨hm (hrun hA' hb), hb'⟩)
  have e3 := N7_4Fin.map_through ((trace_begin hb).trans hA') hΦ rF.closed hiff
  rw [Rm.stop_eq hA, Rm.stop_eq hA', ← e1, h, e3, e2]
  have hsub := rF.through_sub hA' hs
  have hsub' : F.place '' EndChart.base 2 ⊆ closure half := by
    rintro _ ⟨x, hx, rfl⟩; exact N63_6Fin.place_cl rF.val hx
  have hmap : MapsTo Φ (F.place '' EndChart.base 2) (E.place '' EndChart.base 2) := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hc x hx).symm⟩
  rw [N17_2Chart.map_map rF.img_compact rE.img_compact hsub (hΦ.mono hsub') hmap rE.inv_cont]
  refine N17_2Chart.map_congr hsub ?_
  rintro _ ⟨x, hx, rfl⟩
  show E.inv (Φ (F.place x)) = _
  rw [hc x hx, rE.inv_place hx, rF.inv_place hx]

/-! ### The two ends -/

variable {s : Side} {c : OneCut} {ρ R : ℝ}

/-- The observed region. -/
abbrev Ob : Region := pt '' ball (0:ℂ) 1

theorem ob_sub : Ob ∩ closure half ⊆ pt '' ball (0:ℂ) 2 := inter_subset_left.trans (image_mono (ball_subset_ball (by norm_num)))

theorem ob_open : IsOpen Ob := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball

theorem rm_a (hR : 0 < R) : Rm (Ea R) Ob :=
  N63_6Fin.rm_of (valid_of (id_bch (3*R)) hR (by linarith)) ob_open ob_sub

theorem rm_b (h : Chd s c ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) : Rm (Eb c R) Ob :=
  N63_6Fin.rm_of (valid_of h.bch hR hRρ) ob_open ob_sub

theorem base_pt {x : Sph} (hx : x ∈ EndChart.base 2) : ∃ z : ℂ, x = pt z ∧ 0 ≤ z.im ∧ ‖z‖ ≤ 2 := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z, rfl, (cap_im hz).1, (cap_im hz).2⟩

/-- The room of the first end is the half-disk of radius `R`. -/
theorem room_a (hR : 0 < R) {y : Sph} : y ∈ (Ea R).room Ob ↔ ∃ z : ℂ, y = pt z ∧ 0 ≤ z.im ∧ ‖z‖ < R := by
  have hR0 : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  constructor
  · rintro ⟨x, ⟨⟨z, hz, rfl⟩, hx⟩, rfl⟩
    obtain ⟨z', h1, h2, -⟩ := base_pt hx
    obtain rfl := OnePoint.coe_injective h1
    refine ⟨(R:ℂ) * z, rfl, ?_, ?_⟩
    · show 0 ≤ ((R:ℂ) * z).im
      rw [Complex.im_ofReal_mul]; exact mul_nonneg hR.le h2
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]; nlinarith [mem_ball_zero_iff.1 hz]
  · rintro ⟨z, rfl, h1, h2⟩
    have h3 : ‖z / R‖ < 1 := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact h2
    have h4 : 0 ≤ (z / R).im := by rw [Complex.div_ofReal_im]; exact div_nonneg h1 hR.le
    refine ⟨pt (z / R), ⟨⟨_, mem_ball_zero_iff.2 h3, rfl⟩, N63_6Fin.mem_base h4 (mem_ball_zero_iff.2 (h3.trans one_lt_two))⟩, ?_⟩
    exact congrArg pt (mul_div_cancel₀ z hR0)

theorem comm_b (h : Chd s c ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) {x : Sph} (hx : x ∈ EndChart.base 2) : Fo c ((Eb c R).place x) = (Ea R).place x := by
  obtain ⟨z, rfl, h1, h2⟩ := base_pt hx
  exact (h.Gi_spec (scale_mem hR h1 h2 hRρ)).2.2.2

theorem back_b (h : Chd s c ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) {q : Sph} (hq : q ∈ closure half) (hr : Fo c q ∈ (Ea R).room Ob) : q ∈ (Eb c R).room Ob := by
  obtain ⟨x, hx, he⟩ := hr
  refine ⟨x, hx, ?_⟩
  obtain ⟨z, rfl, h1, h2⟩ := base_pt hx.2
  exact (h.Gi_uniq (scale_mem hR h1 h2 hRρ) hq he.symm).symm

theorem Fo_maps (h : Chd s c ρ) : MapsTo (Fo c) (closure half) (closure half) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := cover_surj h.cu.v_mem hx
  rw [Fo_cov h.cu h.gen h.start hy]
  exact cover_out h.cu.u (N57_2Fin.Ph_mem h.gen hy)

theorem seed_b (h : Chd s c ρ) (hR : 0 < R) (hu : ‖(c.u)⁻¹‖ < R) : pt (-(c.v)⁻¹) ∈ (Eb c R).room Ob := by
  have hR0 : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have h3 : ‖-(c.u)⁻¹ / R‖ < 1 := by rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hu
  have h4 : 0 ≤ (-(c.u)⁻¹ / R).im := by rw [Complex.div_ofReal_im]; exact div_nonneg (N57_2Fin.neg_inv_mem h.cu.u).le hR.le
  refine ⟨pt (-(c.u)⁻¹ / R), ⟨⟨_, mem_ball_zero_iff.2 h3, rfl⟩, N63_6Fin.mem_base h4 (mem_ball_zero_iff.2 (h3.trans one_lt_two))⟩, ?_⟩
  show pt (Gi c ((R:ℂ) * (-(c.u)⁻¹ / R))) = pt (-(c.v)⁻¹)
  rw [mul_div_cancel₀ _ hR0, h.centre]

/-- The bank starts at the target. -/
theorem bank_start {v : ℂ} {Z : BankPair} {X : Curve} (hv : v ∈ H) (hZ : Is Z X) (hO : ContinuousOn (coverDisk v) Z.closed) (hX : X.finish = pt 0) (e : Side) :
    ((Z e).map (coverOut v)).start = pt (-v⁻¹) := by
  have h1 : IsCompact (Z e).trace := (N9_8.isClosed_trace _).isCompact
  rw [N17_2Chart.map_eq h1 subset_rfl (out_cont hv hO e), N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
  have h2 : (Z e).rep 0 = pt 0 := (N17_2Chart.run_coe (Z e) 0).symm.trans ((hZ.ord.1 e).2.1.trans hX)
  rw [h2]
  show exchange (diskToHalf v (coverDisk v (pt 0))) = _
  have hd0 : diskToHalf v (pt 0) = pt v := by simp [diskToHalf, pt]
  rw [N57_2Fin.cov_zero, hd0]
  exact N33_1Fin.exchange_pt fun h0 => by rw [h0] at hv; exact lt_irrefl _ (show (0:ℝ) < (0:ℂ).im from hv)

variable {r' : Radial} {Z Z' : BankPair} {t : ℝ≥0}

/-- **The bank and the bank after the cut agree up to the exit.** -/
theorem stop_bank (h : Chd s c ρ) (hR : 0 < R) (hRρ : 2 * R < ρ) (hu : ‖(c.u)⁻¹‖ < R) (hw : Whole c.r) (S : Stp c.r c.t r' c.v Z')
    (hZ : Is Z (liftC c.r)) (hO : ContinuousOn (coverDisk c.u) Z.closed) (ht : 0 < t) (hc : Rcut c.r (c.t + t))
    (hq : toOut c.u (pt (c.r.tip (c.t + t))) ∉ (Ea R).room Ob) (e : Side) :
    (Ea R).stop Ob ((Z e).map (coverOut c.u)) = (Eb c R).stop Ob ((Z' e).map (coverOut c.v)) := by
  obtain ⟨a, ha, b, hb, h1, h2, h3, h4⟩ := pt_bank hw h.gen h.cu h.start S hZ hO ht hc e
  have oZ := out_cont h.cu.u hO e
  have oZ' := out_cont h.cu.v_mem S.occ.2.1 e
  refine stop_chart (rm_a hR) (rm_b h hR hRρ) (Fo_cont h.cu) (Fo_maps h) (fun x hx => comm_b h hR hRρ hx) (fun q hq => back_b h hR hRρ hq) ?_ h2 ha hb h1
    (by rw [h3]; exact hq) (by rw [h4]; exact hq) ?_
  · rw [N4_1.trace_map_compact (N9_8.isClosed_trace _).isCompact subset_rfl oZ]
    rintro _ ⟨q, hq, rfl⟩; exact cover_out h.cu.u (hZ.sub (N47_2Fin.walk_closed e hq))
  · rw [bank_start h.cu.v_mem S.is S.occ.2.1 (N57_2Fin.lift_end S.gen S.whole) e]
    exact seed_b h hR hu

end IGBlueprint.Lib.N63_7Fin
