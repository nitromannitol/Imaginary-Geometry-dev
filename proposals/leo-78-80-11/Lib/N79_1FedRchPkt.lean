import IGBlueprint.Lib.N79_1FedRchPka
import IGBlueprint.Lib.N79_1FedRchCor
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N9_4FinCnjA
import IGBlueprint.Lib.N7_4PassChart
import IGBlueprint.Lib.N5_3PocketWordAssemble

/-!
# `PockStep` of node 79.1

`pockStep`: the corner at a landing point is the exit of a pocket, whose chart is the chart of the corner after `jou`. The chord of the pocket is the image of the ray
of the side `e`: first the half circle, then the flank of the corner.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Cov

variable {e : Side} {Ψ : ℂ → ℂ} {α : ℂ → ℝ} {r x₀ u : ℝ}

theorem halfDisk_cap : halfDisk 1 ⊆ cap1 := fun z hz => ⟨(mem_ball_zero_iff.1 hz.2).le, (show 0 < z.im from hz.1).le⟩

theorem cap_sub (hr : 2 < r) : cap1 ⊆ closure (halfDisk r) := fun z hz => by
  rw [half_cap (by linarith)]; exact ⟨hz.1.trans (by linarith), hz.2⟩

theorem disk_sub (hr : 2 < r) : halfDisk 1 ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball (by linarith) hz.2⟩

/-- The map of the half disc, moved by `u`. -/
def mv (Ψ : ℂ → ℂ) (u : ℝ) (z : ℂ) : ℂ := Ψ z - u

section
variable (hC : Corn Ψ α r x₀ e)
include hC

theorem mv_cont : ContinuousOn (mv Ψ u) cap1 := (hC.cont.mono (cap_sub hC.two)).sub continuousOn_const

theorem mv_inj : InjOn (mv Ψ u) cap1 := fun _ ha _ hb h => hC.inj (cap_sub hC.two ha) (cap_sub hC.two hb) (sub_left_injective h)

theorem mv_open : IsOpen (mv Ψ u '' halfDisk 1) := by
  have ho : IsOpen (halfDisk 1) := QuantumZipper.isOpen_H.inter isOpen_ball
  exact N79_1Ring.isOpen_image_of_injOn ho ((hC.diff.mono (disk_sub hC.two)).sub_const (u:ℂ)) ((mv_inj hC).mono halfDisk_cap) ho subset_rfl

theorem mv_up {z : ℂ} (hz : z ∈ halfDisk 1) : 0 < (mv Ψ u z).im := by
  unfold mv; rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hC.up (disk_sub hC.two hz)

theorem mv_wall {a : ℝ} (ha : a ∈ e.ray) (h : |a| ≤ 1) : mv Ψ u a = (((Ψ a).re - u : ℝ) : ℂ) := by
  have h1 := hC.wall a ha (by linarith [hC.two])
  unfold mv
  apply Complex.ext <;> simp [h1]

theorem mv_zero : mv Ψ u 0 = ((x₀ - u : ℝ) : ℂ) := by unfold mv; rw [hC.zero]; push_cast; rfl

omit hC in
/-- The image of the open half-plane. -/
theorem half_image : pch e (mv Ψ u) '' half = pt '' (mv Ψ u '' halfDisk 1) := by
  ext q
  constructor
  · rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, (jou_conf e).2.2 hζ, rfl⟩, pch_pt.symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have h0 : z ≠ 0 := ne_of_im hz.1
    exact ⟨pt (tj e z), ⟨_, tj_half hz, rfl⟩, by rw [pch_pt, jou_tj (halfDisk_cap hz) h0]⟩

/-- The closed half-plane outside the open one and the ray `e` has real image. -/
theorem edge_real {q : Sph} (hq : q ∈ closure half) (h1 : q ∉ half) (h2 : q ∉ e.physicalRay) : ∃ y : ℝ, pch e (mv Ψ u) q = realPt y := by
  rcases shut_cases hq with rfl | ⟨ζ, h, rfl⟩
  · exact ⟨_, by rw [pch_pole, mv_zero hC]; rfl⟩
  have h3 : ζ.im = 0 := le_antisymm (not_lt.1 fun h4 => h1 ⟨ζ, h4, rfl⟩) h
  have h4 : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simpa using h3)
  rw [h4] at h2 ⊢
  rcases lt_trichotomy (e.sign * ζ.re) 0 with h5 | h5 | h5
  · have h6 : ζ.re ∈ e.opp.ray := by show 0 < e.opp.sign * ζ.re; cases e <;> simp only [Side.sign, Side.opp] at h5 ⊢ <;> linarith
    obtain ⟨a, a1, a2, a3⟩ := jou_wall h6
    exact ⟨_, by rw [pch_pt, a3, mv_wall hC a1 a2.le]; rfl⟩
  · have h6 : ζ.re = 0 := by cases e <;> simp only [Side.sign] at h5 <;> linarith
    have h7 : jou e ((0:ℝ):ℂ) = (e.sign : ℂ) := by
      have h8 : (e.sign : ℂ) ≠ 0 := by cases e <;> simp [Side.sign]
      have h9 : (e.sign : ℂ) ∈ cap1 := ⟨by cases e <;> simp [Side.sign], by simp⟩
      have h10 : tj e (e.sign : ℂ) = ((0:ℝ):ℂ) := by cases e <;> simp [tj, Side.sign] <;> norm_num
      rw [← h10]; exact jou_tj h9 h8
    rw [h6, pch_pt, h7]
    exact ⟨_, by rw [mv_wall hC (a := e.sign) (by show 0 < e.sign * e.sign; cases e <;> simp [Side.sign]) (by cases e <;> simp [Side.sign])]; rfl⟩
  · exact (h2 ⟨_, h5, rfl⟩).elim

end

/-- The chord of the pocket. -/
def crd (e : Side) (F : ℂ → ℂ) : Curve := (alongRay e).map (pch e F)

/-- The pocket at the corner. -/
def pck (hC : Corn Ψ α r x₀ e) (u : ℝ) : Pocket :=
  ⟨e.opp, 0, 1, ⟨mv Ψ u '' halfDisk 1, mv_open hC⟩, pch e (mv Ψ u), fun ζ => α (jou e ζ) + joa e ζ⟩

theorem crd_facts (hC : Corn Ψ α r x₀ e) : (crd e (mv Ψ u)).Simple ∧ (crd e (mv Ψ u)).run 0 = pch e (mv Ψ u) (pt 0) ∧ (crd e (mv Ψ u)).run 1 = pch e (mv Ψ u) pole ∧
    (crd e (mv Ψ u)).openTrace = pch e (mv Ψ u) '' e.physicalRay ∧ (crd e (mv Ψ u)).trace = pch e (mv Ψ u) '' ({pt 0, pole} ∪ e.physicalRay) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hc := (N9_4Fin.ray_chord e)
  have h1 := N7_4.map_ends_and_openTrace hK hc.2.2 (pch_cont (e := e) (mv_cont (u := u) hC)) (pch_inj (mv_inj hC)) (N7_4.alongRay_simple e)
  rw [hc.1, hc.2.1, N9_4Fin.ray_open_trace] at h1
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, ?_⟩
  rw [← N9_4Fin.ray_split]
  exact (N9_3Fin.map_facts' hK hc.2.2 (pch_cont (mv_cont hC))).2.2

theorem ray_not_half {s : Side} {q : Sph} (h : q ∈ ({pt 0, pole} : Set Sph) ∪ s.physicalRay) : q ∉ half := by
  rintro ⟨ζ, hζ, h1⟩
  have hζ' : 0 < ζ.im := hζ
  rcases h with (h | h) | ⟨y, -, h⟩
  · rw [← h1] at h; rw [OnePoint.coe_injective h] at hζ'; simp at hζ'
  · rw [← h1] at h; exact OnePoint.coe_ne_infty _ h
  · rw [← h1] at h; rw [← OnePoint.coe_injective h] at hζ'; simp at hζ'

theorem ray_shut {s : Side} {q : Sph} (h : q ∈ ({pt 0, pole} : Set Sph) ∪ s.physicalRay) : q ∈ closure half := by
  rw [← N9_4Fin.ray_split] at h; exact (N9_4Fin.ray_chord s).2.2 h

/-- The domain is a component of the complement of the chord. -/
theorem pck_comp (hC : Corn Ψ α r x₀ e) : IsComp (H \ (crd e (mv Ψ u)).finiteTrace) (mv Ψ u '' halfDisk 1) := by
  obtain ⟨-, -, -, ho, ht⟩ := crd_facts (u := u) hC
  set A := mv Ψ u '' halfDisk 1 with hA
  have hsub : A ⊆ H \ (crd e (mv Ψ u)).finiteTrace := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mv_up hC hz, fun h => ?_⟩
    have h1 : pt (mv Ψ u z) ∈ pch e (mv Ψ u) '' half := by rw [half_image]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    change pt (mv Ψ u z) ∈ (crd e (mv Ψ u)).trace at h
    rw [ht] at h
    obtain ⟨q, hq, hqe⟩ := h
    obtain ⟨q', hq', hqe'⟩ := h1
    have h2 := pch_inj (mv_inj hC) (ray_shut hq) (subset_closure hq') (hqe.trans hqe'.symm)
    exact ray_not_half hq (h2 ▸ hq')
  have hpc : IsPreconnected A := by
    have h1 : IsPreconnected (halfDisk 1) := ((convex_halfSpace_im_gt 0).inter (convex_ball (0:ℂ) 1)).isPreconnected
    exact h1.image _ ((mv_cont hC).mono halfDisk_cap)
  have hne : (halfDisk 1).Nonempty := ⟨((1/2 : ℝ) : ℂ) * Complex.I, by show 0 < (((1/2 : ℝ) : ℂ) * Complex.I).im; simp, by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; norm_num⟩
  obtain ⟨z, hz⟩ := hne
  have hzA : mv Ψ u z ∈ A := ⟨z, hz, rfl⟩
  refine ⟨_, hsub hzA, (hpc.subset_connectedComponentIn hzA hsub).antisymm ?_⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (mv_open hC) ⟨_, mem_connectedComponentIn (hsub hzA), hzA⟩ ?_
  rintro w ⟨hw, hwC⟩
  have hwH := connectedComponentIn_subset _ _ hwC
  have hcl : closure A ⊆ mv Ψ u '' cap1 := closure_minimal (image_mono halfDisk_cap) (cap1_compact.image_of_continuousOn (mv_cont hC)).isClosed
  obtain ⟨y, hy, rfl⟩ := hcl hw
  have h1 := (thru_bij e).mapsTo hy
  have h2 : pch e (mv Ψ u) (thru e y) = pt (mv Ψ u y) := pch_thru hy
  by_cases h3 : thru e y ∈ half
  · have h4 : pt (mv Ψ u y) ∈ pt '' (mv Ψ u '' halfDisk 1) := by rw [← half_image, ← h2]; exact mem_image_of_mem _ h3
    obtain ⟨w, hw, hwe⟩ := h4
    rwa [OnePoint.coe_injective hwe] at hw
  · exfalso
    by_cases h4 : thru e y ∈ e.physicalRay
    · refine hwH.2 ?_
      show pt (mv Ψ u y) ∈ (crd e (mv Ψ u)).trace
      rw [ht, ← h2]; exact mem_image_of_mem _ (Or.inr h4)
    · obtain ⟨x, hx⟩ := edge_real (u := u) hC h1 h3 h4
      rw [h2] at hx
      have h5 : 0 < (mv Ψ u y).im := hwH.1
      rw [OnePoint.coe_injective hx, Complex.ofReal_im] at h5
      exact lt_irrefl _ h5

theorem pck_strip (hC : Corn Ψ α r x₀ e) : StripChart (pck hC u).chart (onSphere (pck hC u).dom) ((crd e (mv Ψ u)).run 0) ((crd e (mv Ψ u)).run 1) := by
  obtain ⟨-, h0, h1, -, -⟩ := crd_facts (u := u) hC
  have hc := pch_cont (e := e) (mv_cont (u := u) hC)
  have hi := pch_inj (e := e) (mv_inj (u := u) hC)
  have him : pch e (mv Ψ u) '' half = onSphere (pck hC u).dom := half_image
  refine ⟨⟨⟨⟨N1_2.isRegion_half, ⟨?_, ?_⟩, ⟨?_, hi.mono subset_closure, him.symm.subset⟩, hc.mono subset_closure, fun z hz _ => ?_⟩, hc⟩, h0.symm, h1.symm⟩, hi⟩
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (mv_open hC)
  · rw [← him]; exact N1_2.isRegion_half.2.image _ (hc.mono subset_closure)
  · exact him ▸ mapsTo_image _ _
  · have hzH : z ∈ H := by obtain ⟨w, hw, h⟩ := hz; rwa [← OnePoint.coe_injective h]
    obtain ⟨j1, -, j3⟩ := jou_conf e
    have ho : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball
    have h2 := (hC.diff.differentiableAt (ho.mem_nhds (disk_sub hC.two (j3 hzH)))).comp z (j1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH))
    have h1 : localCoord (pck hC u).chart = fun ζ => (Ψ ∘ jou e) ζ - u := by
      funext ζ
      show value (pch e (mv Ψ u) (pt ζ)) = _
      rw [pch_pt]; rfl
    rw [h1]; exact h2.sub_const (u:ℂ)

theorem side_cases {x : ℝ} {s : Side} (h : x ∈ s.opp.ray) : x ∉ s.ray := fun h1 => by
  have h' : 0 < s.opp.sign * x := h
  have h1' : 0 < s.sign * x := h1
  cases s <;> simp only [Side.opp, Side.sign] at h' h1' <;> linarith

/-- The pocket. The shift `u` puts the base on the ray `e.opp`. -/
theorem pck_chord (hC : Corn Ψ α r x₀ e) (hu : ∀ a ∈ e.ray, |a| < 1 → (Ψ (a : ℝ)).re - u ∈ e.opp.ray) : (pck hC u).ofChord (crd e (mv Ψ u)) := by
  obtain ⟨hs, -, -, ho, ht⟩ := crd_facts (u := u) hC
  have harc : (pck hC u).arc (crd e (mv Ψ u)) = crd e (mv Ψ u) := N1_1.part_zero_one _
  refine ⟨le_rfl, one_pos, le_rfl, pck_comp hC, pck_strip hC, ?_, ?_, ?_, by rw [harc]; exact hs, ?_, fun x hx => cal_lim hC hx⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨a, a1, a2, a3⟩ := jou_wall hx
    refine ⟨_, hu a a1 a2, ?_⟩
    show _ = pch e (mv Ψ u) (pt x)
    rw [pch_pt, a3, mv_wall hC a1 a2.le]; rfl
  · rw [ht, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    have h1 := pch_inj (mv_inj hC) (ray_shut hq') (ray_shut (s := e.opp) (Or.inr hq)) h
    subst h1
    obtain ⟨x, hx, rfl⟩ := hq
    rcases hq' with (h2 | h2) | ⟨y, hy, h2⟩
    · have h3 : x = 0 := by have := OnePoint.coe_injective h2; exact_mod_cast this
      subst h3; have : 0 < e.opp.sign * 0 := hx; simp at this
    · exact OnePoint.coe_ne_infty _ h2
    · have h3 : y = x := by have := OnePoint.coe_injective h2; exact_mod_cast this
      subst h3; exact side_cases hx hy
  · rw [harc, ho]
    show pch e (mv Ψ u) '' e.opp.opp.physicalRay = _
    cases e <;> rfl
  · obtain ⟨l1, l2⟩ := cal_lift (e := e) hC u
    refine ⟨l1, fun ζ hζ => ?_⟩
    have h1 : localCoord (pck hC u).chart = fun ζ => Ψ (jou e ζ) - u := by
      funext ζ
      show value (pch e (mv Ψ u) (pt ζ)) = _
      rw [pch_pt]; rfl
    rw [h1]; exact l2 ζ hζ

/-- **`PockStep`.** -/
theorem pockStep : PockStep := by
  intro Ψ α r x₀ e hC
  obtain ⟨B, hB⟩ := cap1_compact.exists_bound_of_continuousOn (hC.cont.mono (cap_sub hC.two))
  have hu : ∀ a ∈ e.ray, |a| < 1 → (Ψ (a : ℝ)).re - e.sign * (B + 1) ∈ e.opp.ray := fun a ha h1 => by
    have h2 := hB a ⟨by rw [Complex.norm_real]; exact h1.le, by simp⟩
    have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h2)
    show 0 < e.opp.sign * _
    cases e <;> simp only [Side.opp, Side.sign] <;> linarith [h3.1, h3.2]
  set u := e.sign * (B + 1) with hue
  have hp := pck_chord hC hu
  have hex : (pck hC u).chart pole = realPt (x₀ - u) := by
    show pch e (mv Ψ u) pole = _
    rw [pch_pole, mv_zero hC]; rfl
  refine ⟨u, pck hC u, _, hp, rfl, hex, fun ζ _ => pch_pt, fun ζ _ => rfl, fun x hx => ?_⟩
  have hm : StrictMonoOn (pck hC u).atReal e.opp.ray := N5_3.pocket_atReal_strictMono hp
  have hx' : 0 < e.opp.sign * x := hx
  have h2x : 2 * x ∈ e.opp.ray := by show 0 < e.opp.sign * (2 * x); linarith
  by_contra hn
  have hn' : e.sign * ((pck hC u).atReal x + u - x₀) ≤ 0 := not_lt.1 hn
  have key : 0 < e.sign * ((x₀ - u) - (pck hC u).atReal (2 * x)) := by
    cases e <;> simp only [Side.sign, Side.opp] at hn' hx' ⊢
    · have := hm hx h2x (by linarith); linarith
    · have := hm h2x hx (by linarith); linarith
  obtain ⟨M, hM, hM2⟩ := atReal_exit hp hex key
  have h3 : |e.opp.sign * (|2 * x| + M + 1)| = |2 * x| + M + 1 := by
    rw [abs_mul, abs_of_pos (show 0 < |2 * x| + M + 1 by positivity)]
    cases e <;> simp [Side.opp, Side.sign]
  have hw : e.opp.sign * (|2 * x| + M + 1) ∈ e.opp.ray := by
    show 0 < e.opp.sign * (e.opp.sign * (|2 * x| + M + 1))
    have : 0 < |2 * x| + M + 1 := by positivity
    cases e <;> simp only [Side.opp, Side.sign] <;> linarith
  have h4 := hM2 _ hw (by rw [h3]; linarith [abs_nonneg (2 * x)])
  have h5 := abs_lt.1 h4
  have h6 := le_abs_self (2 * x)
  have h7 := neg_abs_le (2 * x)
  cases e <;> simp only [Side.sign, Side.opp] at *
  · have := hm h2x hw (by linarith); linarith [h5.1, h5.2]
  · have := hm hw h2x (by linarith); linarith [h5.1, h5.2]

end IGBlueprint.Lib.N79_1FedRch
