import IGBlueprint.Lib.N56_4FinSid
import IGBlueprint.Lib.N56_4FinCht
import IGBlueprint.Lib.N45_1Fin

/-!
# Node 56.4: the disk at the cut `0`

`Dr.base`: the disk map of the past at the cut `0`, with the later path. `exists_nbh`: a flat neighborhood of a contact in which each sheet is
visited on its own side of the cut. `Sd.acl`: later visits are approached from the side of the later sheets. `Nbs.iff`: near the access the points
with `j` later visits are the contacts with the wall `j` turns further.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin (Bd Wl wl_band)
open IGBlueprint.Lib.N56_2Fin (Sh deck_back deck_back' deck_cont near_sheets exists_flat)
open IGBlueprint.Lib.N45_1Fin (drv spast)
open IGBlueprint.Lib.N38_6Fin (Vis)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N29_5Fin (exp_eq_deck)

variable {K ρ : ℝ} {a c : Passage} {d : InwardLift} {w : ℝ → ℝ} {u z : ℂ}

theorem Dr.phys (R : Dr d w) (s : ℝ) : d.phys s = s := by
  have := N45_1Fin.time_phys R.drv.1 s
  rwa [R.time] at this

theorem Dr.gen (R : Dr d w) : AllGen (N45_1Fin.drv w 0) := (N45_1Fin.drives_pre R.drv).allGen 0

/-- The component of the past at the cut. -/
def Uo (d : InwardLift) : Region := onSphere (win (d.regionAt 0))

/-- **The disk map at the cut `0`.** -/
structure Bs (d : InwardLift) (w : ℝ → ℝ) : Prop where
  ext : Extended (d.f 0) disc (Uo d)
  dif : DifferentiableOn ℂ (fun ζ => value (d.f 0 (pt ζ))) D
  val : ∀ t : ℝ≥0, d.f 0 (pt (radialTip (drv w 0) t)) = pt (d.X t)
  rim : ∀ ζ ∈ circle, d.f 0 (pt ζ) ∈ spast d 0
  dis : Disjoint (Uo d) (spast d 0)
  comp : ∀ G : Region, IsPreconnected G → G ⊆ (spast d 0)ᶜ → (G ∩ Uo d).Nonempty → G ⊆ Uo d
  cl : ∀ t, radialTip (drv w 0) t ∈ closure D

theorem Dr.base (R : Dr d w) : Bs d w := by
  have C := N45_1Fin.chart R.drv.1 0
  have e : Uo d = onSphere (win (d.dom 0)) := by unfold Uo InwardLift.regionAt; rw [R.phys]
  obtain ⟨x, hx, hc⟩ := N45_1Fin.dom_comp R.val 0
  rw [← e] at hc
  have hsub : Uo d ⊆ (spast d 0)ᶜ := hc ▸ connectedComponentIn_subset _ _
  have hP := N45_1Fin.drives_pre R.drv
  refine ⟨C.ext, N34_5Fin.chart_diff C.norm, fun t => ?_, fun ζ hζ => ?_, Set.disjoint_left.2 fun y h1 h2 => hsub h1 h2, fun G h1 h2 h3 => ?_, fun t => ?_⟩
  · rw [radialTip, ← hP.read 0 t _ (RadSew.mem_closure_D_cis _)]
    have := hP.tip (0 + t)
    rw [R.phys, zero_add] at this
    show d.f (0 + t) (cpt (w (0 + t))) = _
    rw [zero_add]; exact this
  · have h1 := ArcNonconstancy.mapsTo_frontier C.ext (show pt ζ ∈ unitCircle from ⟨ζ, hζ, rfl⟩)
    exact SphereTopology.frontier_subset_of_isComp_compl (N45_1Fin.spast_compact R.val 0).isClosed ⟨x, hx, hc⟩ h1
  · obtain ⟨y, h4, h5⟩ := h3
    rw [hc] at h5 ⊢
    rw [connectedComponentIn_eq h5]
    exact h1.subset_connectedComponentIn h4 h2
  · exact N23_1Fin.tip_mem_closure R.gen.cont (R.gen.gen0 t)

theorem closed_half (hd : d.valid) : IsClosed (d.L '' Iic 0) ∧ IsClosed (d.L '' Ici 0) := by
  have h := N56_1Fin.re_ends hd
  have hp : IsProperMap d.L := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hd.2.2.2.1, ?_⟩
    have h1 : Tendsto (fun s => ‖d.L s‖) (cocompact ℝ) atTop := by
      rw [cocompact_eq_atBot_atTop]
      refine Tendsto.sup ?_ ?_
      · exact tendsto_atTop_mono (fun s => (le_abs_self _).trans (Complex.abs_re_le_norm _)) h.1
      · exact tendsto_atTop_mono (fun s => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) (tendsto_neg_atBot_atTop.comp h.2)
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)]; exact tendsto_norm_atTop_iff_cobounded.1 h1
  exact ⟨hp.isClosedMap _ isClosed_Iic, hp.isClosedMap _ isClosed_Ici⟩

theorem exp_L (hd : d.valid) (s : ℝ) : Complex.exp (d.L s) = d.X s := (hd.2.2.2.2.1 s).1

theorem sheet_at (hd : d.valid) {s : ℝ} {v : ℂ} (h : d.X s = Complex.exp v) : ∃ k : ℤ, d.L s = deck (-k) v := by
  obtain ⟨n, hn⟩ := exp_eq_deck ((exp_L hd s).trans h)
  exact ⟨-n, by rw [neg_neg]; exact hn⟩

variable {g : ℝ → ℂ} {S B : Set ℂ} {later : ℤ → Prop} {j : ℕ} {F : ℂ ≃ₜ ℂ} {ε δ : ℝ}

/-- A flat neighborhood in which each sheet keeps its side of the cut. -/
structure Nbs (a c : Passage) (d : InwardLift) (u : ℂ) (g : ℝ → ℂ) (S : Set ℂ) (later : ℤ → Prop) (F : ℂ ≃ₜ ℂ) (ε : ℝ) : Prop
    extends Nbh u (range g) S (spast d 0) F ε where
  sht : ∀ v, F v ∈ ball (0:ℂ) ε → ∀ k ∈ Sh a c v, (later k → deck (-k) v ∉ d.L '' Iic 0) ∧ (¬ later k → deck (-k) v ∉ d.L '' Ici 0)

theorem exists_nbh (H : Lf K ρ a c d) (R : Dr d w) (Q : Sd a c d u g S B later j) (hu : (Sh a c u).Nonempty) (hfin : (Sh a c u).Finite) :
    ∃ F ε, Nbs a c d u g S later F ε := by
  obtain ⟨S', hS⟩ := Q.side
  obtain ⟨F, F0, FL, FS⟩ := exists_flat Q.line hS Q.on
  obtain ⟨c1, c2⟩ := closed_half R.val
  have F0' : F.symm 0 = u := by rw [← F0, F.symm_apply_apply]
  have hd : ∀ k : ℤ, Tendsto (fun v => deck (-k) v) (𝓝 u) (𝓝 (deck (-k) u)) := fun k => (deck_cont _).tendsto u
  have h1 : ∀ᶠ v in 𝓝 u, ∀ k ∈ Sh a c u, (later k → deck (-k) v ∉ d.L '' Iic 0) ∧ (¬ later k → deck (-k) v ∉ d.L '' Ici 0) := by
    refine (eventually_all_finite hfin).2 fun k hk => ?_
    by_cases hl : later k
    · filter_upwards [(hd k).eventually_mem (c1.isOpen_compl.mem_nhds (Q.new k hk hl))] with v hv using ⟨fun _ => hv, fun h => absurd hl h⟩
    · filter_upwards [(hd k).eventually_mem (c2.isOpen_compl.mem_nhds (Q.pre k hk hl))] with v hv using ⟨fun h => absurd h hl, fun _ => hv⟩
  have h2 : ∀ᶠ y in 𝓝 (0:ℂ), F.symm y ∈ ball u 1 ∧ Sh a c (F.symm y) ⊆ Sh a c u ∧ ∀ k ∈ Sh a c u,
      (later k → deck (-k) (F.symm y) ∉ d.L '' Iic 0) ∧ (¬ later k → deck (-k) (F.symm y) ∉ d.L '' Ici 0) := by
    have : Tendsto F.symm (𝓝 0) (𝓝 u) := by have := F.symm.continuous.tendsto 0; rwa [F0'] at this
    exact this.eventually ((show ∀ᶠ v in 𝓝 u, v ∈ ball u 1 from ball_mem_nhds u one_pos).and ((near_sheets H.str hu).and h1))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have hN : ∀ v, F v ∈ ball (0:ℂ) ε → v ∈ ball u 1 ∧ ∀ k ∈ Sh a c v, (later k → deck (-k) v ∉ d.L '' Iic 0) ∧ (¬ later k → deck (-k) v ∉ d.L '' Ici 0) :=
    fun v hv => by
      have := h3 hv; rw [F.symm_apply_apply] at this
      exact ⟨this.1, fun k hk => this.2.2 k (this.2.1 hk)⟩
  have hreal : ∀ v, v ∈ range g ↔ (F v).im = 0 := fun v => by
    constructor
    · intro h
      obtain ⟨x, hx⟩ := FL.subset (mem_image_of_mem F h)
      rw [← hx]; exact Complex.ofReal_im x
    · intro h
      obtain ⟨y, hy, e⟩ := FL.superset (⟨(F v).re, Complex.ext rfl h.symm⟩ : F v ∈ range fun x : ℝ => (x : ℂ))
      exact F.injective e ▸ hy
  refine ⟨F, ε, ⟨hε, F0, hreal, FS, fun v hv => ⟨(hN v hv).1, fun h => ?_, fun h => ?_⟩⟩, fun v hv => (hN v hv).2⟩
  · obtain ⟨i, h4, h5⟩ := Q.vis
    obtain ⟨r, hr⟩ := H.wall _ (h5 v h)
    have h6 : r < 0 := by
      by_contra hc
      exact ((hN v hv).2 i (wl_band H.str (h5 v h))).2 h4 ⟨r, not_lt.1 hc, hr⟩
    refine .inr ⟨_, ⟨r, h6.le, rfl⟩, ?_⟩
    rw [← exp_L R.val, hr, N29_5Fin.exp_deck]
  · rintro (h4 | ⟨_, ⟨r, hr, rfl⟩, e⟩)
    · exact OnePoint.coe_ne_infty _ h4
    · obtain ⟨k, hk⟩ := sheet_at R.val (OnePoint.coe_injective e)
      have h5 : k ∈ Sh a c v := show deck (-k) v ∈ Bd a c from hk ▸ H.band r
      exact ((hN v hv).2 k h5).1 (Q.out k v h h5) ⟨r, hr, hk⟩

/-- **A later visit is approached from the side.** -/
theorem Sd.acl (Q : Sd a c d u g S B later j) (H : Lf K ρ a c d) (R : Dr d w) {v : ℂ} (hv : F v ∈ ball (0:ℂ) ε)
    {k : ℤ} (hk : later k) {r : ℝ≥0} (hr : 0 < r) (e : d.L r = deck (-k) v) : radialTip (drv w 0) r ∈ closure (Ap (d.f 0) S F ε) := by
  have bs := R.base
  rw [mem_closure_iff_nhds]
  intro O hO
  have h1 : ContinuousAt (fun q : ℝ => radialTip (drv w 0) q.toNNReal) (r:ℝ) :=
    R.gen.tip0.continuousAt.comp continuous_real_toNNReal.continuousAt
  have h2 : ContinuousAt (fun q : ℝ => F (deck k (d.L q))) (r:ℝ) := (F.continuous.comp ((deck_cont k).comp R.val.2.2.2.1)).continuousAt
  have h3 := (h1.eventually_mem (by rw [Real.toNNReal_coe]; exact hO)).and ((h2.eventually_mem (by
    rw [e, deck_back]; exact isOpen_ball.mem_nhds hv)).and (Ioi_mem_nhds (NNReal.coe_pos.2 hr)))
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨q, hq, h5⟩ := H.off r (r + η) (by linarith)
  obtain ⟨h6, h7, h8⟩ := h4 (y := q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2])
  refine ⟨_, h6, bs.cl _, deck k (d.L q), ⟨Q.inn k _ hk (by rw [deck_back']; exact h5), h7⟩, ?_⟩
  rw [bs.val, Real.coe_toNNReal _ (le_of_lt h8), ← exp_L R.val]
  show pt (Complex.exp (deck k (d.L q))) = _
  rw [N29_5Fin.exp_deck]

/-- **Later visits and contacts.** -/
theorem Nbs.iff (N : Nbs a c d u g S later F ε) (H : Lf K ρ a c d) (R : Dr d w) (Q : Sd a c d u g S B later j) (hj : 1 ≤ j)
    (C : Crt (d.f 0) u z (range g) S F ε δ) {ζ : ℂ} (hζ : ζ ∈ circle ∩ ball z δ) : ζ ∈ Lv (drv w 0) j ↔ lgm u (d.f 0 (pt ζ)) ∈ B := by
  have bs := R.base
  have hD : circle ⊆ closure D := by rw [N74_1Full.closure_D]; exact sphere_subset_closedBall
  obtain ⟨h1, h2⟩ := C.val ζ ⟨hD hζ.1, hζ.2⟩
  have h3 := C.out ζ hζ
  set v := lgm u (d.f 0 (pt ζ)) with hv
  have h0 : radialTip (drv w 0) 0 = cis (drv w 0 0) := N38_6Fin.tip_zero R.gen
  constructor
  · rintro ⟨-, hs, t, ht, htz⟩
    have hpos : ∀ i, 0 < t i := fun i => pos_iff_ne_zero.2 fun e => hs (by rw [← htz i, e, h0])
    have hX : ∀ i, d.X (t i) = Complex.exp v := fun i => OnePoint.coe_injective (by
      have := bs.val (t i); rw [htz i, h1] at this; exact this.symm)
    choose k hk using fun i => sheet_at R.val (hX i)
    have hks : ∀ i, k i ∈ Sh a c v := fun i => show deck (-k i) v ∈ Bd a c from hk i ▸ H.band _
    have hkl : ∀ i, later (k i) := fun i => by
      by_contra h; exact (N.sht v h2 _ (hks i)).2 h ⟨t i, (t i).2, hk i⟩
    obtain ⟨m, h4, h5⟩ := Q.vis
    have hm := wl_band H.str (h5 v h3)
    have hnt : (Sh a c v).Nontrivial := ⟨m, hm, k ⟨0, hj⟩, hks _, fun e => h4 (e ▸ hkl _)⟩
    have hinj : Function.Injective k := fun i i' e => ht.injective (NNReal.coe_injective (H.once v hnt (k i) (hks i) _ _ (hk i) (by rw [hk i', e])))
    refine Q.many v h3 (Finset.univ.image k) (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]) fun i hi => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨hks i, hkl i⟩
  · intro hB
    obtain ⟨G, hG, h4⟩ := Q.less v h3 hB
    have h5 : ∀ k, ∃ r : ℝ≥0, k ∈ G → 0 < r ∧ d.L r = deck (-k) v := fun k => by
      by_cases hk : k ∈ G
      · obtain ⟨r, hr⟩ := H.wall _ (h4 k hk).2
        have h6 : 0 < r := by
          by_contra hc
          exact (N.sht v h2 k (wl_band H.str (h4 k hk).2)).1 (h4 k hk).1 ⟨r, not_lt.1 hc, hr⟩
        exact ⟨⟨r, h6.le⟩, fun _ => ⟨h6, hr⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose r hr using h5
    have htip : ∀ k ∈ G, radialTip (drv w 0) (r k) = ζ := fun k hk => by
      have h6 : d.f 0 (pt (radialTip (drv w 0) (r k))) = d.f 0 (pt ζ) := by
        rw [bs.val, ← exp_L R.val, (hr k hk).2, N29_5Fin.exp_deck, h1]
      refine C.uniq ζ hζ _ ?_ h6 (Q.acl H R h2 (h4 k hk).1 (hr k hk).1 (hr k hk).2)
      refine (N38_6Fin.tip_closure' R.gen (r k)).resolve_left fun h => ?_
      have h7 := bs.ext.1.2.2.1.mapsTo ⟨_, h, rfl⟩
      rw [h6] at h7
      exact Set.disjoint_left.1 bs.dis h7 (bs.rim ζ hζ.1)
    have hinj : InjOn r G := fun k hk k' hk' e => by
      by_contra hne
      refine N29_5Fin.deck_ne (fun h => hne (neg_injective h)) v ((hr k hk).2.symm.trans ?_)
      rw [e]; exact (hr k' hk').2
    have hcard : (G.image r).card = j := by rw [Finset.card_image_of_injOn hinj, hG]
    refine ⟨hζ.1, fun e => ?_, (G.image r).orderEmbOfFin hcard, ((G.image r).orderEmbOfFin hcard).strictMono, fun i => ?_⟩
    · have h6 := bs.val 0
      rw [h0, ← e, h1] at h6
      obtain ⟨k, hk⟩ := sheet_at R.val (OnePoint.coe_injective h6).symm
      have h7 : k ∈ Sh a c v := show deck (-k) v ∈ Bd a c from hk ▸ H.band _
      by_cases hl : later k
      · exact (N.sht v h2 k h7).1 hl ⟨_, (by simp), hk⟩
      · exact (N.sht v h2 k h7).2 hl ⟨_, (by simp), hk⟩
    · obtain ⟨k, hk, e⟩ := Finset.mem_image.1 ((G.image r).orderEmbOfFin_mem hcard i)
      rw [← e]; exact htip k hk

end IGBlueprint.Lib.N56_4Fin
