import IGBlueprint.Lib.N11_1FinStaWall
import IGBlueprint.Lib.N11_1FinStaLeg
import IGBlueprint.Lib.N16_1FinGeo

/-!
# Node 11.1, the two launches: the pole behind a gate

`cap`: if the pole is in the cap of a gate, the core does not reach the cap. `leg_core`, `leg_cap`: the two ways
to get a `Leg` from a partition and a real Moebius map that fixes `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_1FinSta

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N10_8Fin (mem_closed pt_inj)
open IGBlueprint.Lib.N11_1FinGeo (withRails_eq rect_eq gate_pt gp gp_rail gp_up)
open IGBlueprint.Lib.N16_1Fin (Mob mob mob_mob mob_zero mob_pole)

variable {n : ℕ} {P : Partition n} {N : ℕ} {B δ : ℝ}

/-- The cap of a gate. -/
def capOf (P : Partition n) (i : Fin n) : Set Sph :=
  connectedComponentIn (closure half \ (P.gate i '' transverse)) (P.gate i (1 + rCenter))

/-- The part of the core off one wall. -/
def offWall (P : Partition n) (i : Fin n) : Set Sph :=
  P.core '' {p ∈ closure half | P.core p ∉ P.gate i '' transverse}

theorem near_mem {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : (s : ℂ) ∈ withRails ∧ ((-s : ℝ) : ℂ) ∈ withRails := by
  constructor <;> refine ⟨?_, by simp⟩ <;> rw [Complex.ofReal_re, abs_lt] <;> constructor <;> linarith

theorem right_pre : IsPreconnected {z ∈ withRails | 0 < z.re} := by
  have h1 : {z ∈ withRails | 0 < z.re} = {z : ℂ | -4 < z.re} ∩ {z : ℂ | z.re < 4} ∩ {z : ℂ | 0 ≤ z.im} ∩
      {z : ℂ | z.im ≤ 1} ∩ {z : ℂ | 0 < z.re} := by
    ext z
    simp only [withRails, mem_ofPred_eq, mem_inter_iff, abs_lt, mem_Icc]
    tauto
  rw [h1]
  exact ((((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter (convex_halfSpace_im_ge _)).inter
    (convex_halfSpace_im_le _)).inter (convex_halfSpace_re_gt _) |>.isPreconnected

theorem one_mem : (1 + rCenter : ℂ) ∈ rect ∧ 0 < (1 + rCenter : ℂ).re := by
  have e1 : (1 + rCenter : ℂ).re = 1 := by simp [rCenter]
  have e2 : (1 + rCenter : ℂ).im = 1 / 2 := by simp [rCenter]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [e1, e2] <;> norm_num

theorem right_off (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (h0 : z.re ≠ 0) :
    P.gate i z ∉ P.gate i '' transverse := by
  rintro ⟨w, hw, e⟩
  rw [gate_inj h i hw.1 hz e] at hw
  exact h0 hw.2

theorem right_cap (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (h0 : 0 < z.re) :
    P.gate i z ∈ capOf P i := by
  refine (right_pre.image _ ((gate_cont h i).mono fun w hw => hw.1)).subset_connectedComponentIn
    (mem_image_of_mem _ ⟨rect_sub one_mem.1, one_mem.2⟩) ?_ (mem_image_of_mem _ ⟨hz, h0⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨(gate_ne h i hw.1).1, right_off h i hw.1 hw.2.ne'⟩

theorem cap_sub (P : Partition n) (i : Fin n) : capOf P i ⊆ closure half \ (P.gate i '' transverse) :=
  connectedComponentIn_subset _ _

theorem offWall_pre (h : P.valid N B δ) (i : Fin n) : IsPreconnected (offWall P i) := by
  refine IsPreconnected.image ?_ _ ((core_cont h).mono fun p hp => hp.1)
  refine half_pre.subset_closure (fun p hp => ⟨subset_closure hp, fun h1 => ?_⟩) fun p hp => hp.1
  exact (core_half h hp).2 (mem_iUnion.2 ⟨i, h1⟩)

theorem offWall_sub (h : P.valid N B δ) (i : Fin n) : offWall P i ⊆ closure half \ (P.gate i '' transverse) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨core_maps h hp.1, hp.2⟩

theorem left_off (h : P.valid N B δ) (i : Fin n) {z : ℂ} (hz : z ∈ withRails) (h0 : z.re < 0) :
    P.gate i z ∈ offWall P i := by
  obtain ⟨p, hp, e⟩ := left_mem h i hz h0.le
  exact ⟨p, ⟨hp, e ▸ right_off h i hz h0.ne⟩, e⟩

/-- **The core does not reach the cap that contains the pole.** -/
theorem cap (h : P.valid N B δ) (i : Fin n) (hc : P.inCap i pole) : Disjoint (offWall P i) (capOf P i) := by
  have hR := gp_rail h i
  have ht : ∀ {z : ℂ}, z ∈ withRails → z ∈ N11_1FinRail.tall := fun hz => withRails_eq ▸ hz
  have hrail : ∀ {z : ℂ}, z ∈ withRails → (z.im = 0 ∨ z.im = 1) → gp P i z = (((gp P i z).re : ℝ) : ℂ) :=
    fun hz h1 => Complex.ext (by simp) (by simpa using hR.real _ (ht hz).1 h1)
  set u : ℝ → ℝ := fun s => (gp P i (s : ℂ)).re with hu
  have hm1 : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → (s : ℂ) ∈ withRails := fun hs => by
    refine ⟨?_, by simp⟩
    rw [Complex.ofReal_re, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hIw : Complex.I ∈ withRails := ⟨by simp, by simp⟩
  have hI : gp P i Complex.I = (((gp P i Complex.I).re : ℝ) : ℂ) := hrail hIw (by simp)
  have hrl : ∀ {s : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → gp P i (s : ℂ) = ((u s : ℝ) : ℂ) := fun hs =>
    hrail (hm1 hs) (by simp)
  have h00 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  have huc : ContinuousOn u (Ioo (-1) 1) := Complex.continuous_re.comp_continuousOn
    (hR.cont.comp Complex.continuous_ofReal.continuousOn fun s hs => ht (hm1 hs))
  have hui : InjOn u (Ioo (-1) 1) := fun s hs t hs' e => by
    have h1 := hR.inj (ht (hm1 hs)) (ht (hm1 hs')) (by rw [hrl hs, hrl hs', e])
    exact Complex.ofReal_injective h1
  have hne : u 0 ≠ (gp P i Complex.I).re := fun e => by
    have h1 := hR.inj (ht (hm1 h00)) (ht hIw) (by rw [hrl h00, hI, e])
    simpa using congrArg Complex.im h1
  set v := (gp P i Complex.I).re with hv
  -- one of two near points is between the feet
  obtain ⟨s, hs, hb⟩ : ∃ s ∈ Ioo (-1 : ℝ) 1, s ≠ 0 ∧ (u 0 < u s ∧ u s < v ∨ v < u s ∧ u s < u 0) := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), |u s - u 0| < |v - u 0| := by
      have h2 : ContinuousAt u 0 := huc.continuousAt (Ioo_mem_nhds h00.1 h00.2)
      have h3 : ContinuousAt (fun s => |u s - u 0|) 0 := (h2.sub continuousAt_const).abs
      refine h3.eventually (gt_mem_nhds ?_)
      show |u 0 - u 0| < |v - u 0|
      rw [sub_self, abs_zero]; exact abs_pos.2 (sub_ne_zero.2 hne.symm)
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
    set d := min (e / 2) (1 / 2) with hd
    have hd0 : 0 < d := lt_min (half_pos he) (by norm_num)
    have hd1 : d < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hde : d < e := (min_le_left _ _).trans_lt (half_lt_self he)
    have h3 : |u d - u 0| < |v - u 0| := h2 (by rwa [Real.dist_eq, sub_zero, abs_of_pos hd0])
    have h4 : |u (-d) - u 0| < |v - u 0| := h2 (by rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hd0])
    have hdm : d ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hd1⟩
    have hdm' : -d ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hIs : Icc (-d) d ⊆ Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have a1 : -d ∈ Icc (-d) d := ⟨le_rfl, by linarith⟩
    have a2 : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd0.le⟩
    have a3 : d ∈ Icc (-d) d := ⟨by linarith, le_rfl⟩
    have h5 : u (-d) < u 0 ∧ u 0 < u d ∨ u 0 < u (-d) ∧ u d < u 0 := by
      rcases (huc.mono hIs).strictMonoOn_of_injOn_Icc' (by linarith) (hui.mono hIs) with hm | hm
      · exact Or.inl ⟨hm a1 a2 (by linarith), hm a2 a3 hd0⟩
      · exact Or.inr ⟨hm a1 a2 (by linarith), hm a2 a3 hd0⟩
    rcases lt_or_gt_of_ne hne with h6 | h6
    · rw [abs_of_pos (sub_pos.2 h6)] at h3 h4
      rcases h5 with h7 | h7
      · exact ⟨d, hdm, hd0.ne', Or.inl ⟨h7.2, by linarith [le_abs_self (u d - u 0)]⟩⟩
      · exact ⟨-d, hdm', (neg_ne_zero.2 hd0.ne'), Or.inl ⟨h7.1, by linarith [le_abs_self (u (-d) - u 0)]⟩⟩
    · rw [abs_of_neg (sub_neg.2 h6)] at h3 h4
      rcases h5 with h7 | h7
      · exact ⟨-d, hdm', (neg_ne_zero.2 hd0.ne'), Or.inr ⟨by linarith [neg_abs_le (u (-d) - u 0)], h7.1⟩⟩
      · exact ⟨d, hdm, hd0.ne', Or.inr ⟨by linarith [neg_abs_le (u d - u 0)], h7.2⟩⟩
  -- separation by the wall
  have hgs : P.gate i (s : ℂ) = realPt (u s) := by
    rw [gate_pt h i (ht (hm1 hs)), hrl hs]; rfl
  have hTc : ContinuousOn (gp P i) transverse := hR.cont.mono fun z hz => ht hz.1
  have key : ∀ S : Set Sph, IsPreconnected S → S ⊆ closure half \ (P.gate i '' transverse) →
      P.gate i (s : ℂ) ∈ S → pole ∉ S := fun S hS hSs hSm => by
    refine sep' (J := gp P i '' transverse) (a := u 0) (b := v) (x := u s)
      (transverse_compact.image_of_continuousOn hTc) (transverse_pre.image _ hTc) ?_ hb.2
      ⟨((0 : ℝ) : ℂ), ⟨hm1 h00, by simp⟩, hrl h00⟩ ⟨Complex.I, ⟨hIw, by simp⟩, hI⟩ hS (fun p hp => (hSs hp).1) ?_
      (hgs ▸ hSm)
    · rintro _ ⟨z, hz, rfl⟩
      refine mem_closed.1 ?_
      rw [← gate_pt h i (ht hz.1)]
      exact (gate_ne h i hz.1).1
    · rintro _ ⟨z, hz, rfl⟩ h1
      rw [← gate_pt h i (ht hz.1)] at h1
      exact (hSs h1).2 (mem_image_of_mem _ hz)
  rcases lt_or_gt_of_ne hb.1 with h1 | h1
  · have h2 : P.gate i (s : ℂ) ∈ offWall P i := left_off h i (hm1 hs) (by simpa using h1)
    refine disjoint_left.2 fun p hp hp' => ?_
    exact key (offWall P i ∪ capOf P i)
      ((offWall_pre h i).union p hp hp' isPreconnected_connectedComponentIn)
      (union_subset (offWall_sub h i) (cap_sub P i)) (Or.inl h2) (Or.inr hc)
  · exact absurd hc (key (capOf P i) isPreconnected_connectedComponentIn (cap_sub P i)
      (right_cap h i (hm1 hs) (by simpa using h1)))

/-! ### The change of the half-plane -/

theorem mob_id : Mob id where
  cont := continuous_id
  bij := Function.bijective_id
  half := bijOn_id _
  hol := fun _ _ => differentiableAt_id

/-- A real Moebius map that fixes `0` and sends the pole to a given boundary point. -/
theorem exists_move {ζ : Sph} (h : ζ ∈ closure half) (h1 : ζ ∉ half) (h0 : ζ ≠ pt 0) :
    ∃ m, Mob m ∧ m (pt 0) = pt 0 ∧ m pole = ζ := by
  rcases closed_cases h with h2 | rfl | ⟨c, rfl⟩
  · exact absurd h2 h1
  · exact ⟨id, mob_id, rfl, rfl⟩
  · have hc : c ≠ 0 := by
      rintro rfl; exact h0 N7_3Fin.realPt_zero
    exact ⟨mob c⁻¹, mob_mob _, mob_zero _, by rw [mob_pole (inv_ne_zero hc), inv_inv]⟩

theorem mob_closed {m : SphereMap} (hm : Mob m) : BijOn m (closure half) (closure half) := by
  refine ⟨hm.closed, hm.bij.1.injOn, ?_⟩
  have h1 := hm.homeo.image_closure half
  have h2 : hm.homeo '' half = half := hm.half.image_eq
  rw [h2] at h1
  exact h1.ge

/-- A partition after a change of the half-plane. -/
theorem leg_of (h : P.valid N B δ) {m : SphereMap} (hm : Mob m) {E : Set Sph} (hE : IsPreconnected E)
    (hE1 : E ⊆ closure half) (hE2 : pole ∈ E) (hE3 : P.core (m pole) ∈ E)
    (hE4 : ∀ p ∈ closure half, p ≠ m pole → P.core p ∉ P.wall → P.core p ∉ E) :
    Leg (P.core ∘ m) P.wall E where
  cont := (core_cont h).comp hm.cont.continuousOn hm.closed
  inj := (core_inj h).comp hm.bij.1.injOn hm.closed
  maps := (core_maps h).comp hm.closed
  up := fun p hp => (core_half h (hm.half.mapsTo hp)).1
  holo := by
    have h1 := (N17_2Chart.conformal (fun hp => pole_not (common_sub h hp).1) h.2.2.2.2.1).1
    intro z hz
    have h2 := hm.at hz
    have h3 := (h1 _ h2.2).differentiableAt (QuantumZipper.isOpen_H.mem_nhds h2.2)
    refine ((h3.comp z (hm.hol z hz)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
    show value (P.core (m (pt w))) = value (P.core (pt (localCoord m w)))
    rw [← (hm.at hw).1]
  closedW := wall_closed h
  upW := fun p hp => (core_half h (hm.half.mapsTo hp)).2
  bd := fun x hx => core_bd h (hm.closed (real_mem x)) (fun h1 => by
    obtain ⟨p, hp, e⟩ := hm.half.surjOn h1
    exact real_not x (hm.bij.1 e ▸ hp)) hx
  conn := hE
  sub := hE1
  pE := hE2
  qE := hE3
  dis := fun z hz hW => hE4 _ (hm.closed (mem_closed.2 hz))
    (fun e => OnePoint.coe_ne_infty _ (hm.bij.1 e)) hW

/-- The pole is a point of the core. -/
theorem leg_core (h : P.valid N B δ) {m : SphereMap} (hm : Mob m) (hp : P.core (m pole) = pole) :
    Leg (P.core ∘ m) P.wall {pole} :=
  leg_of h hm isPreconnected_singleton (singleton_subset_iff.2 pole_mem) rfl hp fun _ hp' hne _ e =>
    hne (core_inj h hp' (hm.closed pole_mem) ((mem_singleton_iff.1 e).trans hp.symm))

/-- The pole is behind a gate. -/
theorem leg_cap (h : P.valid N B δ) {m : SphereMap} (hm : Mob m) (i : Fin n) (hc : P.inCap i pole)
    (hp : P.core (m pole) = P.gate i rCenter) :
    ∃ E, Leg (P.core ∘ m) P.wall E := by
  have hK : Convex ℝ {z ∈ rect | 0 ≤ z.re} := by
    have h1 : {z ∈ rect | 0 ≤ z.re} = {z : ℂ | -4 < z.re} ∩ {z : ℂ | z.re < 4} ∩ {z : ℂ | 0 < z.im} ∩
        {z : ℂ | z.im < 1} ∩ {z : ℂ | 0 ≤ z.re} := by
      ext z
      simp only [rect, mem_ofPred_eq, mem_inter_iff, abs_lt, mem_Ioo]
      tauto
    rw [h1]
    exact (((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter (convex_halfSpace_im_gt _)).inter
      (convex_halfSpace_im_lt _) |>.inter (convex_halfSpace_re_ge _)
  have hr : rCenter ∈ {z ∈ rect | 0 ≤ z.re} := by
    have e1 : (rCenter : ℂ).re = 0 := by simp [rCenter]
    have e2 : (rCenter : ℂ).im = 1 / 2 := by simp [rCenter]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [e1, e2] <;> norm_num
  refine ⟨capOf P i ∪ P.gate i '' {z ∈ rect | 0 ≤ z.re}, leg_of h hm ?_ (union_subset ?_ ?_) (Or.inl hc)
    (Or.inr (hp ▸ mem_image_of_mem _ hr)) fun p hp' _ hW => ?_⟩
  · refine isPreconnected_connectedComponentIn.union (P.gate i (1 + rCenter))
      (right_cap h i (rect_sub one_mem.1) one_mem.2) (mem_image_of_mem _ ⟨one_mem.1, one_mem.2.le⟩)
      (hK.isPreconnected.image _ ((gate_cont h i).mono fun z hz => rect_sub hz.1))
  · exact fun p hp => (cap_sub P i hp).1
  · rintro _ ⟨z, hz, rfl⟩
    exact subset_closure (gate_half h i hz.1)
  · have h1 : P.core p ∉ P.gate i '' transverse := fun h2 => hW (mem_iUnion.2 ⟨i, h2⟩)
    rintro (h2 | ⟨z, hz, e⟩)
    · exact disjoint_left.1 (cap h i hc) (mem_image_of_mem _ ⟨hp', h1⟩) h2
    · have hz0 : 0 ≤ z.re := hz.2
      rcases hz0.eq_or_lt with h3 | h3
      · exact h1 (e ▸ mem_image_of_mem _ ⟨rect_sub hz.1, h3.symm⟩)
      · exact right_not h i hz.1 h3 (e ▸ mem_image_of_mem _ hp')

end IGBlueprint.Lib.N11_1FinSta
