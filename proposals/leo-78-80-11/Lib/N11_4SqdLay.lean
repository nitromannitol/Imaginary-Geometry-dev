import IGBlueprint.Lib.N11_4SqdChr
import IGBlueprint.Lib.N11_4ScwFrt

/-! # Node 11.4, the middle of a walk: the shut gate in the chart of the chord before

`Low`: the lift `L` of the long gate. `cut E L`: the part of the half plane which the new chord keeps. It is what the end of the gate cuts off
(`cut_eq`), it is locally connected at every point of its closure (`cut_local`). -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Tfr (ret ret_mem ret_eq ret_cont)

/-- The inner points of the long rectangle. -/
def Inn : Set ℂ := {p | p ∈ long ∧ p.im ∈ Ioo 0 1}

theorem inn_long : Inn ⊆ long := fun _ h => h.1
theorem rect_inn : rect ⊆ Inn := fun _ h => ⟨rect_sub_long h, h.2⟩

theorem long_eq : long = (Complex.reLm ⁻¹' Icc (-4) 4) ∩ (Complex.imLm ⁻¹' Icc 0 1) := by
  ext z; exact ⟨fun h => ⟨abs_le.1 h.1, h.2⟩, fun h => ⟨abs_le.2 h.1, h.2⟩⟩

theorem inn_eq : Inn = (Complex.reLm ⁻¹' Icc (-4) 4) ∩ (Complex.imLm ⁻¹' Ioo 0 1) := by
  ext z; exact ⟨fun h => ⟨abs_le.1 h.1.1, h.2⟩, fun h => ⟨⟨abs_le.2 h.1, Ioo_subset_Icc_self h.2⟩, h.2⟩⟩

theorem inn_conv : Convex ℝ Inn := by
  rw [inn_eq]; exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)

theorem long_compact : IsCompact long := by
  have h1 : IsClosed long := by
    rw [long_eq]; exact (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  refine (isCompact_closedBall (0 : ℂ) 5).of_isClosed_subset h1 fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have := hz.1
  rw [abs_of_nonneg hz.2.1]; linarith [hz.2.2]

/-- A point of the long rectangle is a limit of points of the open rectangle, on the same side of the middle line and of each line `im = c`. -/
theorem long_closure {A : Set ℂ} {m p : ℂ} (hm : m ∈ rect) (hp : p ∈ long)
    (hpA : ∀ t : ℝ, 0 < t → t ≤ 1 → p + t • (m - p) ∈ A) : p ∈ closure (rect ∩ A) := by
  have c : Tendsto (fun t : ℝ => p + t • (m - p)) (𝓝[>] 0) (𝓝 p) := by
    have k : Continuous fun t : ℝ => p + t • (m - p) := by fun_prop
    have e := k.tendsto 0
    simp only [zero_smul, add_zero] at e
    exact e.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  refine ⟨?_, hpA t ht.1 ht.2.le⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hp.1
  obtain ⟨h3, h4⟩ := abs_lt.1 hm.1
  have er : (p + t • (m - p)).re = p.re + t * (m.re - p.re) := by simp
  have ei : (p + t • (m - p)).im = p.im + t * (m.im - p.im) := by simp
  refine ⟨abs_lt.2 ?_, ?_, ?_⟩
  · rw [er]; constructor <;> nlinarith [ht.1, ht.2]
  · rw [ei]; nlinarith [ht.1, ht.2, hp.2.1, hm.2.1]
  · rw [ei]; nlinarith [ht.1, ht.2, hp.2.2, hm.2.2]

theorem long_sub_closure : long ⊆ closure rect := fun p hp => by
  have := long_closure (A := univ) N11_4Scw.rCenter_rect hp fun _ _ _ => mem_univ _
  rwa [inter_univ] at this

/-- **A long gate lifts, with its ends.** -/
theorem lift_long {f : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) {q : ℂ → Sph} (qc : ContinuousOn q long) (hq : MapsTo q Inn R) :
    ∃ L : ℂ → Sph, ContinuousOn L long ∧ MapsTo L Inn half ∧ EqOn (f ∘ L) q long := by
  set h : ℂ → Sph := fun z => ret f (q z) with hh
  have hcl' : long ⊆ closure Inn := long_sub_closure.trans (closure_mono rect_inn)
  have hc : ContinuousOn h Inn := (ret_cont hf hR).comp (qc.mono inn_long) hq
  have hm : ∀ z ∈ Inn, h z ∈ half := fun z hz => ret_mem hf (hq hz)
  have lim : ∀ w ∈ long, ∃ y, Tendsto h (𝓝[Inn] w) (𝓝 y) := by
    intro w hw
    have : (𝓝[Inn] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl' hw)
    let C : {r : ℝ // 0 < r} → Set Sph := fun r => closure (h '' (Metric.ball w r ∩ Inn))
    have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
    have hC : ∀ r, C r ∈ map h (𝓝[Inn] w) := fun r =>
      mem_of_superset (image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w r.2)) self_mem_nhdsWithin)) subset_closure
    have hK : IsPreconnected (⋂ r, C r) := by
      refine isPreconnected_iInter_directed C (fun r s => ⟨⟨min r.1 s.1, lt_min r.2 s.2⟩, ?_, ?_⟩) (fun _ => isClosed_closure) fun r => ?_
      · exact closure_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _))))
      · exact closure_mono (image_mono (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_right _ _))))
      · exact (((convex_ball w r).inter inn_conv).isPreconnected.image _ (hc.mono inter_subset_right)).closure
    have hcl : (⋂ r, C r) ⊆ closure half := fun v hv =>
      closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hm z hz.2) (mem_iInter.1 hv ⟨1, one_pos⟩)
    have hfib : ∀ v ∈ ⋂ r, C r, f v = q w := by
      intro v hv
      by_contra hne
      obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := t2_separation hne
      obtain ⟨O, hO, hvO, hOs⟩ := mem_nhdsWithin.1 (hf.2 v (hcl hv) (hA.mem_nhds h1))
      obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 (qc w hw (hB.mem_nhds h2))
      obtain ⟨_, h4, z, hz, rfl⟩ := mem_closure_iff.1 (mem_iInter.1 hv ⟨r, hr⟩) O hO hvO
      have h5 : f (h z) ∈ A := hOs ⟨h4, subset_closure (hm z hz.2)⟩
      have h6 : q z ∈ B := hrs ⟨hz.1, inn_long hz.2⟩
      rw [show f (h z) = q z from ret_eq hf (hq hz.2)] at h5
      exact disjoint_left.1 h3 h5 h6
    have hsub := fibre_subsingleton hf hR hK hcl hfib
    have hcp : ∀ x, ClusterPt x (map h (𝓝[Inn] w)) → x ∈ ⋂ r, C r := fun x hx =>
      mem_iInter.2 fun r => by
        have := hx.mono (le_principal_iff.2 (hC r))
        rwa [← mem_closure_iff_clusterPt, isClosed_closure.closure_eq] at this
    obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map h (𝓝[Inn] w))
    exact ⟨y, le_nhds_of_unique_clusterPt fun x hx => hsub (hcp x hx) (hcp y hy)⟩
  have gc : ContinuousOn (extendFrom Inn h) long := continuousOn_extendFrom hcl' lim
  have ge : ∀ z ∈ Inn, extendFrom Inn h z = h z := fun z hz => extendFrom_eq (subset_closure hz) (hc z hz)
  have gm : MapsTo (extendFrom Inn h) Inn half := fun z hz => by rw [ge z hz]; exact hm z hz
  have gcl : MapsTo (extendFrom Inn h) long (closure half) := fun z hz => ((gc z hz).mono inn_long).mem_closure (hcl' hz) gm
  refine ⟨extendFrom Inn h, gc, gm, ?_⟩
  refine EqOn.of_subset_closure (s := Inn) (fun z hz => ?_) (hf.2.comp gc gcl) qc inn_long hcl'
  show f (extendFrom Inn h z) = q z
  rw [ge z hz]; exact ret_eq hf (hq hz)

/-! ### The lift of a gate -/

variable {far : Bool} {N : ℕ} {B δ : ℝ} {g : ℂ → Sph} {E : Comparison 1} {L : ℂ → Sph}

theorem common_half (hv : Comparison.validW E N B δ) : E.before.common ⊆ half := common_subset_half (hv.2.2.2.1 false)

/-- `L` is the long gate in the chart of the chord before. -/
structure Low (E : Comparison 1) (g L : ℂ → Sph) : Prop where
  cont : ContinuousOn L long
  maps : MapsTo L Inn half
  pic : EqOn (E.before.d.f ∘ L) g long

theorem exists_low (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) : ∃ L, Low E g L := by
  have hd := (hv.2.2.2.1 false).1
  obtain ⟨L, h1, h2, h3⟩ := lift_long hd.2.1 hd.2.2 hs.cuts.cont fun p hp => hs.cuts.inside p hp.1 hp.2
  exact ⟨L, h1, h2, h3⟩

section
variable (hv : Comparison.validW E N B δ) (hs : Shut far δ g E) (hL : Low E g L)
include hL

theorem Low.closed : MapsTo L long (closure half) := fun p hp =>
  ((hL.cont p hp).mono inn_long).mem_closure (long_sub_closure.trans (closure_mono rect_inn) hp) hL.maps

include hs

theorem Low.inj : InjOn L long := fun p hp q hq e => hs.cuts.inj hp hq (by rw [← hL.pic hp, ← hL.pic hq]; exact congrArg E.before.d.f e)

/-- The rails lie on the line. -/
theorem Low.real {p : ℂ} (hp : p ∈ long) (hi : p.im = 0 ∨ p.im = 1) : ∃ v : ℝ, v ≠ 0 ∧ L p = realPt v := by
  have h1 := hL.closed hp
  have e : E.before.d.f (L p) = g p := hL.pic hp
  have h2 : L p ∉ half := fun k => hs.cuts.rails p hp hi (by rw [← e]; exact mem_image_of_mem _ k)
  generalize hw : L p = w at h1 h2 e
  induction w using OnePoint.rec with
  | infty => exact absurd ⟨p, hp, e.symm⟩ hs.cuts.goal
  | coe z =>
    have h0 : 0 ≤ z.im := N1_1.mem_closure_half h1
    have h3 : z.im = 0 := le_antisymm (not_lt.1 fun k => h2 ⟨z, k, rfl⟩) h0
    have hz : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [h3])
    refine ⟨z.re, fun k => hs.cuts.launch ⟨p, hp, ?_⟩, by show (z : Sph) = pt _; rw [hz]; rfl⟩
    rw [← e]
    show E.before.d.f (z : Sph) = E.before.d.f (pt 0)
    rw [← hz, k]; rfl

theorem Low.half_iff {p : ℂ} (hp : p ∈ long) : L p ∈ half ↔ p ∈ Inn := by
  refine ⟨fun h => ⟨hp, ?_⟩, fun h => hL.maps h⟩
  by_contra k
  have : p.im = 0 ∨ p.im = 1 := by
    by_contra k'
    rw [not_or] at k'
    exact k ⟨lt_of_le_of_ne hp.2.1 (Ne.symm k'.1), lt_of_le_of_ne hp.2.2 k'.2⟩
  obtain ⟨v, -, e⟩ := hL.real hs hp this
  rw [e] at h
  exact N11_4Tfr.real_off v h

theorem Low.ne_pole {p : ℂ} (hp : p ∈ long) : L p ≠ pole := fun e => hs.cuts.goal ⟨p, hp, by rw [← hL.pic hp]; exact congrArg E.before.d.f e⟩

theorem Low.ne_zero {p : ℂ} (hp : p ∈ long) : L p ≠ pt 0 := fun e => hs.cuts.launch ⟨p, hp, by rw [← hL.pic hp]; exact congrArg E.before.d.f e⟩

include hv

theorem Low.gate : EqOn (E.before.gate 0) L withRails := by
  obtain ⟨hd, -, hc, -⟩ := hv.2.2.2.1 false
  refine LiftOf.eq hd (g := g) ⟨(hc 0).1, (hc 0).2.2.1, hs.place false⟩ ⟨hL.cont.mono withRails_sub_long, fun p hp => hL.maps (rect_inn hp), fun p hp => hL.pic (withRails_sub_long hp)⟩

theorem Low.wall_eq : E.before.wall = L '' transverse := by
  have h : ∀ i : Fin 1, E.before.gate i '' transverse = L '' transverse := fun i => by
    rw [Subsingleton.elim i 0]; exact image_congr fun p hp => hL.gate hv hs (N11_4Tfr.trans_sub hp)
  show (⋃ i, E.before.gate i '' transverse) = _
  rw [iUnion_congr h, iUnion_const]

theorem Low.side {p : ℂ} (hp : p ∈ rect) : L p ∈ E.before.common ↔ p.re < 0 := by
  rw [← hL.gate hv hs (N11_4Tfr.rect_sub hp)]
  exact (hv.2.2.2.1 false).2.2.2.2.2.2 0 p hp

theorem Low.front_mem : L ⟨-1, 1/2⟩ ∈ E.before.common := (hL.side hv hs ⟨by norm_num, by norm_num⟩).2 (by norm_num)

/-- **The common part is what the middle line cuts off.** -/
theorem Low.common_eq : E.before.common = connectedComponentIn (wall L transverse)ᶜ (L ⟨-1, 1/2⟩) := by
  obtain ⟨z, hz, e⟩ := (hv.2.2.2.1 false).2.2.2.2.2.1
  have h := hL.front_mem hv hs
  have e : E.before.common = connectedComponentIn (half \ E.before.wall) z := e
  rw [e] at h ⊢
  rw [wall_compl, ← hL.wall_eq hv hs]
  exact connectedComponentIn_eq h

theorem Low.closure_common {p : Sph} (hp : p ∈ closure E.before.common) (hh : p ∈ half) (hn : p ∉ L '' transverse) : p ∈ E.before.common :=
  mem_common_of_closure (hv.2.2.2.1 false) hp hh (by rw [show (E.A false).wall = _ from hL.wall_eq hv hs]; exact hn)

end

end IGBlueprint.Lib.N11_4Sqd
