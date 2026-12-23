import IGBlueprint.Lib.N60_4FinMod
import IGBlueprint.Lib.N60_4FinStp
import IGBlueprint.Lib.N60_3FinArm
import IGBlueprint.Lib.N47_2FinCov

/-!
# Node 60.4: the band of a comparison lifts (`liftStep`)

47.2 gives the band in the plane of the logarithm. The Möbius map `turnUp c` (`T ↦ up (T - c)`) carries it into the cover.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N62_7Fin (up up_inj up_cont up_ne)
open IGBlueprint.Lib.N60_2Fin (cover_up up_zero up_closure lift_eq)
open IGBlueprint.Lib.N47_2Fin (Pre Emb pre_of_ordered pre_map closed_map ordered_of fill_of trace_closed disk_closed disks_eq walk_closed rim_front rim_trace)
open IGBlueprint.Lib.N60_3Fin (Late arm_eq slitMap slitMap_cont wal wal_facts)

variable {d : Fusion} {c : Candidate} {t : ℝ≥0} {X : Curve} {Z : BankPair}

theorem cover_cont (u : ℂ) {x : Sph} (hx : x ≠ pt 0) : ContinuousAt (coverDisk u) x :=
  ContinuousAt.congr (OnePoint.continuous_coe.continuousAt.comp (continuousAt_const.mul (continuousAt_ex hx)))
    (by filter_upwards [isOpen_ne.mem_nhds hx] with y hy using (coverDisk_ex u hy).symm)

theorem map_congr {f g : SphereMap} (h : ∀ x ∈ X.trace, f x = g x) : X.map f = X.map g :=
  N1_2.ofFun_congr fun s hs => h _ ⟨s, hs, rfl⟩

theorem map_self {f : SphereMap} (h : ∀ x ∈ X.trace, f x = x) : X.map f = X :=
  (map_congr (g := id) h).trans (N62_7Fin.ofFun_run X)

theorem map_comp {f g : SphereMap} (hf : ContinuousOn f X.trace) (hg : ContinuousOn g (f '' X.trace)) : (X.map f).map g = X.map (g ∘ f) :=
  N17_2Chart.map_map (N37_3.isCompact_trace X) ((N37_3.isCompact_trace X).image_of_continuousOn hf) Subset.rfl hf (mapsTo_image _ _) hg

/-- The map `T ↦ up (T - c)` of the sphere. -/
def turnUp (c : ℂ) : Sph ≃ₜ Sph where
  toFun x := exchange (turnBy (-Complex.I) (translate (-c) x))
  invFun x := translate c (turnBy Complex.I (exchange x))
  left_inv x := by
    show translate c (turnBy Complex.I (exchange (exchange (turnBy (-Complex.I) (translate (-c) x))))) = x
    rw [N3_2.exchange_exchange, turnBy_inv (by simp), trans_inv (by ring)]
  right_inv x := by
    show exchange (turnBy (-Complex.I) (translate (-c) (translate c (turnBy Complex.I (exchange x))))) = x
    rw [trans_inv (by ring), turnBy_inv (by simp), N3_2.exchange_exchange]
  continuous_toFun := N17_2Rev.continuous_exchange.comp ((turnBy_cont _ (by simp)).comp (N5_2.continuous_translate _))
  continuous_invFun := (N5_2.continuous_translate _).comp ((turnBy_cont _ (by simp)).comp N17_2Rev.continuous_exchange)

theorem turnUp_pt (c T : ℂ) : turnUp c (pt T) = up (T - c) := by
  show exchange (turnBy (-Complex.I) (translate (-c) (pt T))) = exchange (pt _)
  rw [trans_pt, turnBy_pt, sub_eq_add_neg]

theorem turnUp_at (c : ℂ) {T : ℂ} (h : T ≠ c) : turnUp c (pt T) = pt (-(-Complex.I * (T - c))⁻¹) := by
  rw [turnUp_pt]; exact N59_2Fin.exchange_of_ne (mul_ne_zero (by simp) (sub_ne_zero.2 h))

/-- The closed band is the path filled from below. -/
theorem cover_fill (hZ : Z.ordered X) (hs : Z.closed ⊆ closure half) : Z.closed = coverFill X.trace := by
  have hp := pre_of_ordered hZ
  obtain ⟨hc, hn⟩ := closed_facts hZ
  have hq : north (-1) ∈ Z.closedᶜ := fun h => by
    obtain ⟨w, hw, e⟩ := (N5_3Fin.closed_half_cases (hs h)).resolve_left (OnePoint.coe_ne_infty _)
    rw [← OnePoint.coe_injective e] at hw; simp at hw; linarith
  have hfr : frontier Z.closed ⊆ X.trace := by
    rw [rim_front hp hc fun e => hq (e ▸ mem_univ _)]; exact rim_trace hp
  have hq' : north (-1) ∈ X.traceᶜ := fun h => hq (trace_closed hp h)
  unfold coverFill
  rw [← compl_inj_iff, compl_compl]
  refine Subset.antisymm (hn.isPreconnected.subset_connectedComponentIn hq (compl_subset_compl.2 (trace_closed hp))) ?_
  refine N14_1.subset_of_frontier isPreconnected_connectedComponentIn hc.isOpen_compl (fun x hx h => ?_) ⟨_, mem_connectedComponentIn hq', hq⟩
  rw [frontier_compl] at h
  exact connectedComponentIn_subset _ _ hx (hfr h)

theorem emb_up {A : BankPair} {l : SphereMap} {w : ℂ} (h1 : ∀ C ∈ A.disks, ∀ z ∈ C.U, l z ≠ pole ∧ l z ≠ pt w) :
    Emb (turnUp w) (A.projected l) ((fun C => C.image l) '' A.disks) := by
  refine ⟨(turnUp w).continuous.continuousOn, (turnUp w).injective.injOn, ?_, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩ ⟨z, hz, e⟩
    exact (h1 B hB z hz).1 e
  · rintro _ ⟨B, hB, rfl⟩ z ⟨y, hy, e⟩
    have hzw : z ≠ w := fun h => (h1 B hB y hy).2 (by rw [e, h])
    have h0 : -Complex.I * (z - w) ≠ 0 := mul_ne_zero (by simp) (sub_ne_zero.2 hzw)
    have h2 : DifferentiableAt ℂ (fun T : ℂ => -(-Complex.I * (T - w))⁻¹) z := by fun_prop (disch := assumption)
    refine ⟨fun h => OnePoint.coe_ne_infty _ ((turnUp_at w hzw).symm.trans h), h2.congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hzw] with v hv
    exact congrArg value (turnUp_at w hv)

/-- The map `g` carries the band `A` of `X` into the cover. -/
structure Up (u : ℂ) (A : BankPair) (X : Curve) (g : SphereMap) : Prop where
  cont : ContinuousOn g A.closed
  back : ∀ z ∈ A.closed, coverDisk u (g z) = z
  half : ∀ z ∈ A.closed, g z ∈ closure half
  ne : ∀ z ∈ A.closed, g z ≠ pt 0
  root : g X.start = pole
  ord : (A.projected g).ordered (X.map g)
  closed : (A.projected g).closed = g '' A.closed
  disks : ∀ C ∈ (A.projected g).disks, C.U ⊆ IGBlueprint.half

theorem Up.cov {u : ℂ} {A : BankPair} {g : SphereMap} (h : Up u A X g) {B : Set Sph} (hB : B ⊆ A.closed) :
    ContinuousOn (coverDisk u) (g '' B) := by
  rintro _ ⟨z, hz, rfl⟩
  exact (cover_cont _ (h.ne z (hB hz))).continuousWithinAt

theorem start_disc {a : ℝ} : pt (cis a) ∉ disc := by
  rintro ⟨z, hz, e⟩
  rw [OnePoint.coe_injective e, show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff] at hz
  exact lt_irrefl _ (hz.trans_eq (Complex.norm_exp_ofReal_mul_I _).symm)

theorem exists_up {K : ℝ} {A : BankPair} {u : ℂ} (hu : u ∈ H) (hb : A.bandLaw K X) (hstart : X.start = pt (cis (2 * u.arg)))
    (h0 : pt 0 ∉ A.closed) : ∃ g, Up u A X g := by
  obtain ⟨l, l1, -, l3, l4, l5, m1, m2, -, m4⟩ := N47_2Fin.coverStep K A X u hu hb hstart h0 0
  set w : ℂ := ((2 * u.arg + (0 : ℤ) * fullTurn : ℝ) : ℂ) * Complex.I with hw
  have hew : Complex.exp w = cis (2 * u.arg) := by rw [hw]; unfold cis; congr 2; push_cast; ring
  have hXA := trace_closed (pre_of_ordered hb.1)
  have hlog : ∀ z ∈ A.closed, pt (Complex.exp (value (l z))) = z := fun z hz => (l5 z ⟨hz, fun e => h0 (e ▸ hz)⟩).2
  have hup : ∀ z ∈ A.closed, turnUp w (l z) = up (value (l z) - w) := fun z hz => by
    conv_lhs => rw [show l z = pt (value (l z)) from (pt_value (l5 z ⟨hz, fun e => h0 (e ▸ hz)⟩).1).symm]
    exact turnUp_pt _ _
  have hback : ∀ z ∈ A.closed, coverDisk u (turnUp w (l z)) = z := fun z hz => by
    rw [hup z hz, cover_up, ← hew, ← Complex.exp_add, add_sub_cancel, hlog z hz]
  have hhalf : ∀ z ∈ A.closed, turnUp w (l z) ∈ closure half := fun z hz => by
    rw [hup z hz]
    refine up_closure ?_
    have h1 : ‖Complex.exp (value (l z))‖ ≤ 1 := by
      have h2 := hb.2.2.1 hz
      rw [← hlog z hz] at h2
      exact (N47_2Fin.mem_cdisc (z := Complex.exp (value (l z)))).1 h2
    rw [Complex.norm_exp] at h1
    have h3 : w.re = 0 := by rw [hw]; simp
    rw [Complex.sub_re, h3, sub_zero]; exact Real.exp_le_one_iff.1 h1
  have hstA : X.start ∈ A.closed := hXA ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hroot : turnUp w (l X.start) = pole := by rw [l1, turnUp_pt, sub_self, up_zero]
  have hdisk : ∀ C ∈ A.disks, C.U ⊆ disc := fun C hC =>
    open_disc (by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.1) ((subset_closure.trans (disk_closed hC)).trans hb.2.2.1)
  have hdA : ∀ C ∈ A.disks, C.U ⊆ A.closed := fun C hC => subset_closure.trans (disk_closed hC)
  have hnw : ∀ C ∈ A.disks, ∀ z ∈ C.U, l z ≠ l X.start := fun C hC z hz e =>
    start_disc (a := 2 * u.arg) (by rw [← hstart, ← l4 (hdA C hC hz) hstA e]; exact hdisk C hC hz)
  have hE : Emb (turnUp w) (A.projected l) (A.projected l).disks := by
    rw [m4]
    exact emb_up fun C hC z hz => ⟨(l5 z ⟨hdA C hC hz, fun e => h0 (e ▸ hdA C hC hz)⟩).1, fun e => hnw C hC z hz (e.trans l1.symm)⟩
  obtain ⟨n1, n2, n3⟩ := ordered_homeo (turnUp w) m1 hE
  have hcl : ContinuousOn (turnUp w ∘ l) A.closed := (turnUp w).continuous.comp_continuousOn l3
  have hXe : (X.map l).map (turnUp w) = X.map (turnUp w ∘ l) := map_comp (l3.mono hXA) (turnUp w).continuous.continuousOn
  have hWA : (A.projected l).projected (turnUp w) = A.projected (turnUp w ∘ l) := funext fun s =>
    map_comp (l3.mono (walk_closed s)) (turnUp w).continuous.continuousOn
  rw [hWA, hXe] at n1
  rw [hWA, m2, ← image_comp] at n2
  rw [hWA, m4] at n3
  refine ⟨turnUp w ∘ l, hcl, hback, hhalf, fun z hz => by show turnUp w (l z) ≠ _; rw [hup z hz]; exact up_ne _, hroot, n1, n2, fun C hC => ?_⟩
  refine open_half (by obtain ⟨m, hm, -⟩ := hC.2.2.2; exact hm.1.1.1.2.1.1) ((subset_closure.trans (disk_closed hC)).trans ?_) fun h1 => ?_
  · rw [n2]; rintro _ ⟨z, hz, rfl⟩; exact hhalf z hz
  · rw [n3] at hC
    obtain ⟨_, ⟨B, hB, rfl⟩, rfl⟩ := hC
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h1
    exact hnw B hB z hz ((turnUp w).injective (e.trans hroot.symm))

/-- The lifted path. -/
theorem up_lift {A : BankPair} {g : SphereMap} (hF : Fused d) (ht : t ≤ Fusion.time d) (hA : ((Fusion.r d).arc t).trace ⊆ A.closed)
    (h : Up d.u A ((Fusion.r d).arc t) g) : ((Fusion.r d).arc t).map g = coverTrace d.u ((Fusion.r d).arc t) := by
  obtain ⟨E, φ, L⟩ := exists_lg hF
  have hT : (0 : ℝ) < Fusion.time d := hF.time
  have hc : ((t : ℝ) / Fusion.time d) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT).2 ht⟩
  refine (lift_eq (u := d.u) (L.scaled hc) (by rw [mul_zero, L.zero]) ?_).trans (L.lift_arc hF ht).2.symm
  rw [← L.arc_eq hF ht]
  obtain ⟨f0, -, f2⟩ := N7_4Fin.map_facts' (h.cont.mono hA)
  refine ⟨(L.lift_arc hF ht).1.1, f0.trans h.root, ?_, fun h1 => ?_, ?_, ?_⟩
  · rw [f2]; rintro _ ⟨z, hz, rfl⟩; exact h.half z (hA hz)
  · obtain ⟨s, hs, e⟩ := h1
    have h2 : pt 0 ∈ (((Fusion.r d).arc t).map g).trace := ⟨s, Ioo_subset_Icc_self hs, e⟩
    rw [f2] at h2
    obtain ⟨z, hz, e⟩ := h2
    exact h.ne z (hA hz) e
  · rw [f2]; exact h.cov hA
  · rw [map_comp (h.cont.mono hA) (h.cov hA)]
    exact map_self fun z hz => h.back z (hA hz)

/-- The arm is the walk in the disc, seen in the half-plane. -/
theorem arm_banks (hu : d.u ∈ H) (h : Late d c t) (s : Side) :
    c.originalArm d.K d.w d.g s = (c.banks d.K d.w d.u d.g s).map (diskToHalf d.u) := by
  have hsm : ∀ q ∈ (wal d c s).trace, slitMap d c q ∈ closure half := fun q hq => by
    have h1 : MapsTo (c.slit d.K d.w d.g).state.chart half half := fun x hx => (h.slit.geo.up hx).1
    exact (N47_2Fin.turn_frame h.valid.1 h.valid.2.1).maps' (h1.closure_of_continuousOn h.slit.geo.cont ((wal_facts h s).2.2.2 hq))
  have hsc : ContinuousOn (slitMap d c) (wal d c s).trace := (slitMap_cont h).mono (wal_facts h s).2.2.2
  have e2 : c.banks d.K d.w d.u d.g s = (wal d c s).map (roundIn d.u ∘ slitMap d c) := rfl
  rw [e2]
  refine (arm_eq h s).trans ?_
  rw [map_comp ((N47_2Fin.continuousOn_roundIn hu).comp hsc hsm) (N59_2Fin.continuous_diskToHalf d.u hu).continuousOn]
  exact map_congr fun q hq => ((N47_2Fin.dth_roundIn hu (hsm q hq)).2).symm

/-- **The band of a comparison lifts.** -/
theorem lifted (hF : Fused d) (h : Late d c t) : ∃ W, Lifted d c t W := by
  have hu := hF.pos
  have hb : (c.banks d.K d.w d.u d.g).bandLaw d.K ((Fusion.r d).arc t) := by
    rw [show (Fusion.r d).arc t = _ from h.rep.2]; exact h.comp.2.2.1
  have h0 : pt 0 ∉ (c.banks d.K d.w d.u d.g).closed := by rw [hb.2.1]; exact h.out
  obtain ⟨E, φ, L⟩ := exists_lg hF
  obtain ⟨g, G⟩ := exists_up hu hb (L.lift_arc hF h.lt.le).1.1 h0
  have hXA := trace_closed (pre_of_ordered hb.1)
  have hproj : ((c.banks d.K d.w d.u d.g).projected g).projected (coverDisk d.u) = c.banks d.K d.w d.u d.g := funext fun s =>
    (map_comp (G.cont.mono (walk_closed s)) (G.cov (walk_closed s))).trans (map_self fun z hz => G.back z (walk_closed s hz))
  have hWc : ((c.banks d.K d.w d.u d.g).projected g).closed ⊆ closure half := by
    rw [G.closed]; rintro _ ⟨z, hz, rfl⟩; exact G.half z hz
  have ho := G.ord
  rw [up_lift hF h.lt.le hXA G] at ho
  refine ⟨_, ⟨ho, cover_fill ho hWc, hWc, G.disks⟩, hproj, fun s => ?_, ?_⟩
  · rw [arm_banks hu h s]
    have h1 : ContinuousOn (coverDisk d.u) ((c.banks d.K d.w d.u d.g).projected g s).trace := by
      show ContinuousOn _ ((c.banks d.K d.w d.u d.g s).map g).trace
      rw [(N7_4Fin.map_facts' (G.cont.mono (walk_closed s))).2.2]; exact G.cov (walk_closed s)
    rw [show coverIn d.u = diskToHalf d.u ∘ coverDisk d.u from rfl,
      ← map_comp h1 (N59_2Fin.continuous_diskToHalf d.u hu).continuousOn]
    congr 1
    exact (congrFun hproj s).symm
  · rw [G.closed]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [G.back z hz, G.back y hy] at e; rw [e]

end IGBlueprint.Lib.N60_4Fin
