import IGBlueprint.Lib.N11_4FrWRoom
import IGBlueprint.Lib.S2_N11_4StageChart
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N17_2Moves

/-!
# Node 11.4: what is left of the region of a chord after a cut

`left d a t` is the image of the half plane under the chart after the cut. It is open (`left_open`), misses the cut
(`left_disj`), absorbs the connected sets which miss the cut (`left_absorb`), its boundary inside the region lies on the
cut (`left_edge`), and it reaches the goal (`left_goal`). The second half: the same in the disc coordinate `mob I`, and
`joined_of`, `arc_join` for the condition `Joined`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 InteractingSLE
open QuantumZipper (H fwdHull)

variable {d : ChordData} {a : Stage} {t : ℝ≥0}

/-- What is left of the region of `d` after the cut. -/
def left (d : ChordData) (a : Stage) (t : ℝ≥0) : Set Sph := d.f '' (a.zipChart t '' half)

/-- A point of the line is not sent into the region. -/
theorem bd_off (hd : d.good) {p : Sph} (hp : p ∈ closure half) (hn : p ∉ half) : d.f p ∉ d.region := by
  have hc := psi_cont (Φ := id) hd I_im_pos continuousOn_id (mapsTo_id _)
  have hi := psi_inj (Φ := id) hd I_im_pos (mapsTo_id _) (injOn_id _)
  have hD := psi_diff (Φ := id) (g := id) hd I_im_pos (fun _ _ => rfl) differentiableOn_id (mapsTo_id _)
  have h1 : ‖mob I p‖ = 1 := by
    refine le_antisymm (mob_norm_le I_im_pos hp) (not_lt.1 fun h => hn ?_)
    rw [← Ez_mob I_im_pos hp, ← half_ball I_im_pos]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 h)
  have h2 := disc_boundary hD hc hi h1
  rw [psi_image I_im_pos, image_id] at h2
  refine fun h => h2 ?_
  have e : psi d id I (mob I p) = mob I (d.f p) := by
    show mob I (d.f (Ez I (mob I p))) = _
    rw [Ez_mob I_im_pos hp]
  rw [e]
  exact mem_image_of_mem _ h

theorem cut_data (hs : SlitMap a t) : ∃ S Ω : Set ℂ, Cut S Ω ∧ (a.segment t).trace = pt '' S ∧
    a.zipChart t '' half = pt '' Ω := by
  obtain ⟨b, hb, hbt, hzc, hbη, -⟩ := stage_cut hs
  have ht0 : 0 < t := hs.2.2.1
  have hbseg : b.segment t = a.segment t := by
    unfold Stage.segment Curve.ofFun
    refine congrArg _ (congrArg _ (funext fun p => propext (forall_congr' fun u => ?_)))
    dsimp only
    rw [hbη _ (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2))]
  have hbg := hb.1
  obtain ⟨-, -, -, -, hZim, -⟩ := N10_7Fin.zp_stage hb ht0 hbt
  refine ⟨b.η '' Icc 0 t, H \ fwdHull b.toDrive.realDriver t, ⟨isCompact_Icc.image_of_continuousOn
    (hbg.1.2.1.mono fun s hs => (ENNReal.coe_le_coe.2 hs.2).trans hbt.le), ?_, (hbg.1.2.2 t hbt).1,
    (hbg.1.2.2 t hbt).2⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hbg.2.1 s ((ENNReal.coe_le_coe.2 hs.2).trans hbt.le)
  · rw [← hbseg, seg_trace hbg ht0 hbt]
  · rw [← hzc]
    exact hZim

theorem seg_sub (hs : SlitMap a t) : (a.segment t).trace ⊆ closure half := by
  obtain ⟨S, Ω, h, e, -⟩ := cut_data hs
  rw [e]
  rintro _ ⟨z, hz, rfl⟩
  exact mem_closure_pt.2 (h.im z hz)

theorem cut_trace (hd : d.good) (hs : SlitMap a t) :
    ((a.segment t).map d.f).trace = d.f '' (a.segment t).trace := trace_map_on _ hd.2.1.2 (seg_sub hs)

theorem left_eq {Ω : Set ℂ} (h : a.zipChart t '' half = pt '' Ω) : left d a t = d.f '' (pt '' Ω) := by
  rw [← h]; rfl

theorem omega_half {S Ω : Set ℂ} (h : Cut S Ω) : pt '' Ω ⊆ half := by
  rintro _ ⟨z, hz, rfl⟩
  exact mem_half.2 (h.subset hz).1

theorem left_open (hd : d.good) (hs : SlitMap a t) : IsOpen (left d a t) := by
  obtain ⟨S, Ω, h, -, e⟩ := cut_data hs
  rw [left_eq e]
  exact isOpen_image_uniform hd.2.1 hd.2.2 (omega_half h) (OnePoint.isOpenEmbedding_coe.isOpenMap _ h.isOpen)

theorem left_sub (hs : SlitMap a t) : left d a t ⊆ d.region := by
  obtain ⟨S, Ω, h, -, e⟩ := cut_data hs
  rw [left_eq e]
  exact image_mono (omega_half h)

theorem left_disj (hd : d.good) (hs : SlitMap a t) : Disjoint (left d a t) ((a.segment t).map d.f).trace := by
  obtain ⟨S, Ω, h, e1, e⟩ := cut_data hs
  rw [cut_trace hd hs, left_eq e, e1, disjoint_left]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, he⟩
  have hzh : pt z ∈ half := omega_half h ⟨z, hz, rfl⟩
  by_cases hwh : pt w ∈ half
  · have := pt_inj (hd.2.1.1.2.2.1.injOn hwh hzh he)
    exact (h.subset hz).2 (this ▸ hw)
  · exact bd_off hd (mem_closure_pt.2 (h.im w hw)) hwh (he ▸ mem_image_of_mem _ hzh)

/-- **A connected part of the region which misses the cut lies in what is left, or misses it.** -/
theorem left_absorb (hd : d.good) (hs : SlitMap a t) {A : Set Sph} (hA : IsPreconnected A) (hAr : A ⊆ d.region)
    (hAc : Disjoint A ((a.segment t).map d.f).trace) (hm : (A ∩ left d a t).Nonempty) : A ⊆ left d a t := by
  obtain ⟨S, Ω, h, e1, e⟩ := cut_data hs
  rw [cut_trace hd hs, e1] at hAc
  rw [left_eq e] at hm ⊢
  have hb := hd.2.1.1.2.2.1
  have hho : IsOpen half := N17_2Far.isOpen_half
  have h1 := hA.preimage_of_isOpenMap (f := fun p : half => d.f p)
    (fun p q e => Subtype.ext (hb.injOn p.2 q.2 e)) (fun U hU => by
      have e : (fun p : half => d.f p) '' U = d.f '' (Subtype.val '' U) := by rw [image_image]
      rw [e]
      exact isOpen_image_uniform hd.2.1 hd.2.2 (Subtype.coe_image_subset _ _) (hho.isOpenMap_subtype_val _ hU))
    (fun p hp => by
      obtain ⟨q, hq, e⟩ := hAr hp
      exact ⟨⟨q, hq⟩, e⟩)
  have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
  set C : Set ℂ := pt ⁻¹' (Subtype.val '' ((fun p : half => d.f p) ⁻¹' A)) with hC
  have hCe : pt '' C = Subtype.val '' ((fun p : half => d.f p) ⁻¹' A) := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨⟨_, ⟨z, hz, rfl⟩⟩, -, rfl⟩
    exact ⟨z, rfl⟩
  have hCp : IsPreconnected C := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing (X := ℂ)).isPreconnected_image.1 ?_
    change IsPreconnected (pt '' C)
    rw [hCe]
    exact h2
  have hCm : ∀ z ∈ C, pt z ∈ half ∧ d.f (pt z) ∈ A := by
    rintro z ⟨⟨p, hp⟩, hpA, e⟩
    have e' : p = pt z := e
    subst e'
    exact ⟨hp, hpA⟩
  have hCΩ : C ⊆ Ω := by
    refine h.absorb hCp (fun z hz => ⟨mem_half.1 (hCm z hz).1, fun hzS => ?_⟩) ?_
    · exact disjoint_left.1 hAc (hCm z hz).2 ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
    · obtain ⟨_, hx, _, ⟨z, hz, rfl⟩, rfl⟩ := hm
      exact ⟨z, ⟨⟨pt z, omega_half h ⟨z, hz, rfl⟩⟩, hx, rfl⟩, hz⟩
  intro x hx
  obtain ⟨p, hp, rfl⟩ := hAr hx
  obtain ⟨z, hz, rfl⟩ := id hp
  exact ⟨_, ⟨z, hCΩ ⟨⟨_, hp⟩, hx, rfl⟩, rfl⟩, rfl⟩

/-- **The boundary of what is left, inside the region, lies on the cut.** -/
theorem left_edge (hd : d.good) (hs : SlitMap a t) {p : Sph} (hp : p ∈ closure (left d a t))
    (hn : p ∉ left d a t) (hr : p ∈ d.region) : p ∈ ((a.segment t).map d.f).trace := by
  by_contra hc
  obtain ⟨S, Ω, h, e1, e⟩ := cut_data hs
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hr
  have hzS : z ∈ H \ S := by
    refine ⟨hz, fun hzS => hc ?_⟩
    rw [cut_trace hd hs, e1]
    exact ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
  have ho : IsOpen (H \ S) := QuantumZipper.isOpen_H.sdiff h.compact.isClosed
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho z hzS
  set A : Set Sph := d.f '' (pt '' ball z r) with hA
  have hbh : pt '' ball z r ⊆ half := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_half.2 (hb hw).1
  have hAo : IsOpen A := isOpen_image_uniform hd.2.1 hd.2.2 hbh (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
  have hzA : d.f (pt z) ∈ A := ⟨_, ⟨z, mem_ball_self hr, rfl⟩, rfl⟩
  have hAp : IsPreconnected A := ((convex_ball z r).isPreconnected.image _ pt_cont.continuousOn).image _
    (hd.2.1.2.mono (hbh.trans subset_closure))
  refine hn (left_absorb hd hs hAp (image_mono hbh) ?_ (mem_closure_iff.1 hp _ hAo hzA) hzA)
  rw [cut_trace hd hs, e1, disjoint_left]
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, he⟩
  have hwh : pt w ∈ half := hbh ⟨w, hw, rfl⟩
  by_cases hvh : pt v ∈ half
  · have := pt_inj (hd.2.1.1.2.2.1.injOn hvh hwh he)
    exact (hb hw).2 (this ▸ hv)
  · exact bd_off hd (mem_closure_pt.2 (h.im v hv)) hvh (he ▸ mem_image_of_mem _ hwh)

/-- What is left reaches the goal. -/
theorem left_goal (hd : d.good) (hs : SlitMap a t) {O : Set Sph} (hO : O ∈ 𝓝 (d.f pole)) : (O ∩ left d a t).Nonempty := by
  obtain ⟨S, Ω, h, -, e⟩ := cut_data hs
  obtain ⟨R, hR1, hR⟩ := h.far
  have hpole : pole ∈ closure half := by
    have := Ez_mem (ζ := I) I_im_pos.le (x := 1) (by simp)
    rwa [Ez_one] at this
  have h1 : Tendsto (fun r : ℝ => pt ((r : ℂ) * I)) atTop (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      refine tendsto_norm_atTop_iff_cobounded.1 ?_
      refine tendsto_abs_atTop_atTop.congr fun r => ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · filter_upwards [eventually_gt_atTop R] with r hr
      exact subset_closure (omega_half h ⟨_, hR r hr, rfl⟩)
  have h2 := (hd.2.1.2 pole hpole).tendsto.comp h1
  obtain ⟨r, hr1, hr2⟩ := ((h2.eventually hO).and (eventually_gt_atTop R)).exists
  refine ⟨_, hr1, ?_⟩
  rw [left_eq e]
  exact ⟨_, ⟨_, hR r hr2, rfl⟩, rfl⟩

/-! ### The disc coordinate -/

theorem mob_open {O : Set Sph} (hO : IsOpen O) (hh : O ⊆ half) : IsOpen (mob I '' O) := by
  have e : mob I '' O = ball (0:ℂ) 1 ∩ Ez I ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_ball_zero_iff.2 (dsc_lt (hh hp)), by
        rw [mem_preimage, Ez_mob I_im_pos (subset_closure (hh hp))]; exact hp⟩
    · rintro ⟨-, hx⟩
      exact ⟨_, hx, mob_Ez I_im_pos x⟩
  rw [e]
  exact isOpen_ball.inter (hO.preimage (Ez_cont I_im_pos))

theorem dom_open (hd : d.good) (hs : SlitMap a t) : IsOpen (dom d a t) :=
  mob_open (left_open hd hs) ((left_sub hs).trans hd.2.2)

/-- Points near a compact set, in the disc coordinate. -/
theorem sep {A O : Set Sph} (hA : IsCompact A) (hAh : A ⊆ closure half) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ A, ∀ p ∈ closure half, ‖mob I p - mob I q‖ ≤ ε → p ∈ O := by
  have h1 : IsCompact (mob I '' A) := hA.image_of_continuousOn (dsc_cont.mono hAh)
  have h2 : IsCompact (mob I '' (closure half \ O)) :=
    (isClosed_closure.isCompact.diff hO).image_of_continuousOn (dsc_cont.mono diff_subset)
  have h3 : Disjoint (mob I '' A) (mob I '' (closure half \ O)) := by
    rw [disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, e⟩
    exact hp.2 (dsc_inj hp.1 (hAh hq) e ▸ hAO hq)
  obtain ⟨ε, hε, h⟩ := h3.exists_thickenings h1 h2.isClosed
  refine ⟨ε / 2, by positivity, fun q hq p hp hpq => ?_⟩
  by_contra hn
  have k1 : mob I p ∈ thickening ε (mob I '' (closure half \ O)) :=
    self_subset_thickening hε _ (mem_image_of_mem _ ⟨hp, hn⟩)
  refine disjoint_left.1 h (mem_thickening_iff.2 ⟨mob I q, mem_image_of_mem _ hq, ?_⟩) k1
  rw [dist_eq_norm]
  linarith

/-- A uniform ball about a compact part of an open set. -/
theorem balls {A O : Set Sph} (hA : IsCompact A) (hO : IsOpen O) (hh : O ⊆ half) (hAO : A ⊆ O) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ A, ball (mob I q) c ⊆ mob I '' O := by
  have h1 : IsCompact (mob I '' A) := hA.image_of_continuousOn (dsc_cont.mono ((hAO.trans hh).trans subset_closure))
  obtain ⟨c, hc, h⟩ := h1.exists_thickening_subset_open (mob_open hO hh) (image_mono hAO)
  exact ⟨c, hc, fun q hq => (ball_subset_thickening (mem_image_of_mem _ hq) c).trans h⟩

/-- Points close in the disc coordinate are close on the sphere. -/
theorem ez_unif {ρ : ℝ} (hρ : 0 < ρ) : ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ p ∈ closure half, ∀ q ∈ closure half,
    ‖mob I p - mob I q‖ ≤ ℓ → sdist p q < ρ := by
  by_contra! hcon
  have h0 : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  choose! p hp q hq hpq hlt using fun n : ℕ => hcon _ (h0 n)
  obtain ⟨x, -, φ, hφ, h1⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    fun n => mem_closedBall_zero_iff.2 (mob_norm_le I_im_pos (hp n))
  have m3 : Tendsto (fun n => mob I (p (φ n)) - mob I (q (φ n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hpq _) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h2 : Tendsto (fun n => mob I (q (φ n))) atTop (𝓝 x) := by
    have := (show Tendsto (fun n => mob I (p (φ n))) atTop (𝓝 x) from h1).sub m3
    simpa using this
  have e1 : Tendsto (fun n => p (φ n)) atTop (𝓝 (Ez I x)) :=
    (((Ez_cont I_im_pos).tendsto x).comp h1).congr fun n => Ez_mob I_im_pos (hp _)
  have e2 : Tendsto (fun n => q (φ n)) atTop (𝓝 (Ez I x)) :=
    (((Ez_cont I_im_pos).tendsto x).comp h2).congr fun n => Ez_mob I_im_pos (hq _)
  have h3 := N17_2Moves.tendsto_sdist e1 e2
  rw [CurveBorel.sdist_self] at h3
  exact absurd (ge_of_tendsto h3 (Eventually.of_forall fun n => hlt _)) (not_le.2 hρ)

theorem dom_edge (hd : d.good) (hs : SlitMap a t) {x : ℂ} (hx : x ∈ closure (dom d a t)) (hn : x ∉ dom d a t) :
    ∃ p ∈ closure half, mob I p = x ∧ p ∈ closure (left d a t) ∧ p ∉ left d a t := by
  have hsub : left d a t ⊆ half := (left_sub hs).trans hd.2.2
  have h1 : ‖x‖ ≤ 1 := by
    have : dom d a t ⊆ closedBall 0 1 := by
      rintro _ ⟨p, hp, rfl⟩
      exact mem_closedBall_zero_iff.2 (dsc_lt (hsub hp)).le
    exact mem_closedBall_zero_iff.1 (closure_minimal this isClosed_closedBall hx)
  refine ⟨Ez I x, Ez_mem I_im_pos.le h1, mob_Ez I_im_pos x, ?_, fun h => hn ⟨_, h, mob_Ez I_im_pos x⟩⟩
  have h2 : MapsTo (Ez I) (dom d a t) (left d a t) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Ez_mob I_im_pos (subset_closure (hsub hp))]
    exact hp
  exact h2.closure (Ez_cont I_im_pos) hx

/-- `Joined` from the pieces of the boundary: `G` contains the boundary near `q`. -/
theorem joined_of {D G : Set ℂ} (hD : IsOpen D) {q : ℂ} (hq : q ∈ D) {ℓ ε : ℝ} (hℓ : ℓ ≤ ε)
    (hG : ∀ x ∈ closure D, x ∉ D → ‖x - q‖ ≤ ℓ → x ∈ G)
    (hj : ∀ x ∈ G, ∀ y ∈ G, ‖x - q‖ ≤ ℓ → ‖y - q‖ ≤ ℓ → ∃ B : Set ℂ, IsCompact B ∧ IsPreconnected B ∧
      Disjoint B D ∧ x ∈ B ∧ y ∈ B ∧ B ⊆ closedBall q ε) : Joined D q ℓ ε := by
  intro x hx y hy hxq hyq
  obtain ⟨x', A, cA, pA, mA, mA', dA, ca, na, la, sA⟩ := reach hD hq hx
  obtain ⟨y', A', cA', pA', mB, mB', dB, cb, nb, lb, sB⟩ := reach hD hq hy
  obtain ⟨B, cB, pB, dM, m1, m2, sM⟩ := hj x' (hG _ ca na (la.trans hxq)) y' (hG _ cb nb (lb.trans hyq))
    (la.trans hxq) (lb.trans hyq)
  refine ⟨A ∪ B ∪ A', (cA.union cB).union cA', ?_,
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dA, dM⟩, dB⟩, Or.inl (Or.inl mA), Or.inr mB,
    union_subset (union_subset (sA.trans (closedBall_subset_closedBall (hxq.trans hℓ))) sM)
      (sB.trans (closedBall_subset_closedBall (hyq.trans hℓ)))⟩
  exact IsPreconnected.union y' (Or.inr m2) mB' (IsPreconnected.union x' mA' m1 pA pB) pA'

theorem trace_range (k : Curve) : k.trace = range k.rep := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, by rw [Curve.run, dif_pos hu]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, by rw [Curve.run, dif_pos u.2]⟩

/-- Two close points of a curve of a compact family of simple curves are joined along the curve. -/
theorem arc_join {k : Curve} (hk : k.trace ⊆ closure half) {ρ ε0 : ℝ}
    (hmod : ∀ σ σ' : unitInterval, σ ≤ σ' → sdist (k.rep σ) (k.rep σ') < ρ →
      ∀ τ τ' : unitInterval, τ ∈ Icc σ σ' → τ' ∈ Icc σ σ' → sdist (k.rep τ) (k.rep τ') < 2 * ε0)
    {p q : Sph} (hp : p ∈ k.trace) (hq : q ∈ k.trace) (hpq : sdist p q < ρ) :
    ∃ B : Set ℂ, IsCompact B ∧ IsPreconnected B ∧ mob I p ∈ B ∧ mob I q ∈ B ∧ B ⊆ mob I '' k.trace ∧
      B ⊆ closedBall (mob I p) (9 * (2 * ε0)) := by
  have hr := trace_range k
  obtain ⟨σ, hσ⟩ := hr ▸ hp
  obtain ⟨τ, hτ⟩ := hr ▸ hq
  have hsd : sdist (k.rep (min σ τ)) (k.rep (max σ τ)) < ρ := by
    rcases le_total σ τ with h | h
    · rwa [min_eq_left h, max_eq_right h, hσ, hτ]
    · rwa [min_eq_right h, max_eq_left h, hσ, hτ, CurveBorel.sdist_comm]
  have hmem : ∀ u, k.rep u ∈ closure half := fun u => hk (hr ▸ mem_range_self u)
  have hc : Continuous fun u => mob I (k.rep u) := dsc_cont.comp_continuous k.rep.continuous hmem
  have hσm : σ ∈ Icc (min σ τ) (max σ τ) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hτm : τ ∈ Icc (min σ τ) (max σ τ) := ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨(fun u => mob I (k.rep u)) '' Icc (min σ τ) (max σ τ), isCompact_Icc.image hc,
    isPreconnected_Icc.image _ hc.continuousOn, ⟨σ, hσm, by simp only [hσ]⟩, ⟨τ, hτm, by simp only [hτ]⟩, ?_, ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact ⟨_, hr ▸ mem_range_self u, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    have h1 := hmod _ _ min_le_max hsd u σ hu hσm
    have h2 := mob_mod Complex.norm_I one_pos (c := 1) (by simp) (hmem u) (hmem σ)
    rw [hσ] at h1 h2
    rw [mem_closedBall, dist_eq_norm]
    refine h2.trans ?_
    have e : (9:ℝ) / 1 ^ 2 = 9 := by norm_num
    rw [e]
    linarith

end IGBlueprint.Lib.N11_4FrW
