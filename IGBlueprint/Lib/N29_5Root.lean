import IGBlueprint.Lib.N29_5Cells
import IGBlueprint.Lib.N29_1LineArgSide

/-! # Node 29.5: a disk parametrization of a cell, conformal in the logarithmic plane.

The Möbius ratio of the logarithmic coordinate has a continuous square root on the closed cell,
which is injective there; its image is a Jordan domain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N29_5

variable {a b c : Passage} {u₁ u₂ v₁ v₂ : ℝ}

/-! ## General plane facts -/

/-- A nonvanishing continuous function on the closed disk has a continuous logarithm. -/
theorem exists_log_closedBall {φ : ℂ → ℂ} (hφ : ContinuousOn φ (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, Complex.exp (L z) = φ z := by
  let ρ : ℂ → ℂ := fun z => z / ((max 1 ‖z‖ : ℝ) : ℂ)
  have hpos : ∀ z : ℂ, (0 : ℝ) < max 1 ‖z‖ := fun z => lt_max_of_lt_left one_pos
  have hρc : Continuous ρ :=
    continuous_id.div (continuous_ofReal.comp (continuous_const.max continuous_norm))
      fun z => ofReal_ne_zero.2 (hpos z).ne'
  have hρm : ∀ z, ρ z ∈ closedBall (0 : ℂ) 1 := by
    intro z
    rw [mem_closedBall_zero_iff]
    simp only [ρ, norm_div, Complex.norm_real, Real.norm_of_nonneg (hpos z).le]
    exact (div_le_one (hpos z)).2 (le_max_right _ _)
  have hρid : ∀ z ∈ closedBall (0 : ℂ) 1, ρ z = z := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    simp [ρ, max_eq_left hz]
  have hc : Continuous fun z => φ (ρ z) := hφ.comp_continuous hρc hρm
  let f : C(ℂ, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨φ (ρ z), h0 _ (hρm z)⟩, hc.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.log (φ (ρ 0))) (Subtype.ext (Complex.exp_log (h0 _ (hρm 0))))
  refine ⟨F, F.continuous.continuousOn, fun z hz => ?_⟩
  have := congrArg Subtype.val (congrFun hF z)
  simpa [f, hρid z hz] using this

/-- The inverse of an injective continuous map on a compact set is continuous. -/
theorem continuousOn_invFunOn_compact {h : ℂ → ℂ} {s : Set ℂ} (hs : IsCompact s)
    (hc : ContinuousOn h s) (hi : InjOn h s) :
    ContinuousOn (Function.invFunOn h s) (h '' s) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨h '' (t ∩ s),
    ((hs.inter_left ht).image_of_continuousOn (hc.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx] at hy
    exact ⟨mem_image_of_mem _ ⟨hy, hx⟩, mem_image_of_mem _ hx⟩
  · rintro ⟨⟨x, ⟨hxt, hx⟩, rfl⟩, h2⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hx], h2⟩

/-- The conformal chart of a bounded Jordan domain in the disk. -/
theorem disk_chart {Γ W : Set ℂ} (hΓ : IsJordanCurve Γ) (hopen : IsOpen W) (hconn : IsConnected W)
    (hsub : W ⊆ ball 0 1) (hfr : frontier W = Γ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ContinuousOn g (closedBall 0 1) ∧
      InjOn g (closedBall 0 1) ∧ g '' ball 0 1 = W ∧ g '' closedBall 0 1 = closure W := by
  have hbound : IsBounded W := isBounded_ball.subset hsub
  obtain ⟨f, ⟨⟨-, -, hbij, -, hdiff⟩, hfc⟩, hfi⟩ := (jordan_domain hΓ hopen hconn hsub hfr).1
  have hclD : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    change closure (pt '' ball (0 : ℂ) 1) = _
    rw [(frontier_pt isOpen_ball isBounded_ball).1, closure_ball _ one_ne_zero]
  have hmapcl : MapsTo f (closure disc) (pt '' closure W) := by
    have h := (show MapsTo f disc (pt '' W) from hbij.mapsTo).closure_of_continuousOn hfc
    rwa [(frontier_pt hopen hbound).1] at h
  set g : ℂ → ℂ := fun z => value (f (pt z)) with hg
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, pt z ∈ closure disc :=
    fun z hz => hclD ▸ mem_image_of_mem pt hz
  have hgf : ∀ z ∈ closedBall (0 : ℂ) 1, f (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨w, -, h⟩ := hmapcl (hmem z hz)
    have e : g z = w := by simp only [hg, ← h]; rfl
    rw [e, h]
  have hptc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hgc : ContinuousOn g (closedBall 0 1) := by
    have h1 : ContinuousOn (fun z => f (pt z)) (closedBall (0 : ℂ) 1) :=
      hfc.comp hptc.continuousOn hmem
    intro z hz
    have hv : ContinuousAt value (f (pt z)) := by
      rw [hgf z hz]
      change ContinuousAt value ((g z : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact ContinuousAt.comp_continuousWithinAt (f := fun z => f (pt z)) hv (h1 z hz)
  have hgi : InjOn g (closedBall 0 1) := by
    intro z hz w hw h
    have : f (pt z) = f (pt w) := by rw [hgf z hz, hgf w hw, h]
    exact pt_inj (hfi (hmem z hz) (hmem w hw) this)
  have hball : g '' ball 0 1 = W := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, h⟩ := hbij.mapsTo (show pt z ∈ disc from mem_image_of_mem _ hz)
      have e : g z = w := by simp only [hg, ← h]; rfl
      rw [e]; exact hw
    · intro w hw
      obtain ⟨p, ⟨z, hz, rfl⟩, h⟩ := hbij.surjOn (mem_image_of_mem pt hw)
      exact ⟨z, hz, by simp only [hg, h]; rfl⟩
  refine ⟨g, ?_, hgc, hgi, hball, ?_⟩
  · intro z hz
    have hzd : pt z ∈ disc := mem_image_of_mem _ hz
    have hne : f (pt z) ≠ pole := by
      rw [hgf z (ball_subset_closedBall hz)]
      exact OnePoint.coe_ne_infty _
    exact (hdiff z hzd hne).differentiableWithinAt
  · apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, h⟩ := hmapcl (hmem z hz)
      have e : g z = w := by simp only [hg, ← h]; rfl
      rw [e]; exact hw
    · refine closure_minimal ?_ ((isCompact_closedBall _ _).image_of_continuousOn hgc).isClosed
      rw [← hball]
      exact image_mono ball_subset_closedBall

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem differentiableAt_of_exp_eq {l h : ℂ → ℂ} {z : ℂ} (hl : ContinuousAt l z)
    (hh : DifferentiableAt ℂ h z) (he : ∀ᶠ w in 𝓝 z, Complex.exp (l w) = h w) :
    DifferentiableAt ℂ l z := by
  have hz : Complex.exp (l z) = h z := he.self_of_nhds
  have h0 : h z ≠ 0 := hz ▸ Complex.exp_ne_zero _
  have him : ∀ᶠ w in 𝓝 z, (l w - l z).im ∈ Ioo (-Real.pi) Real.pi := by
    have hc : ContinuousAt (fun w => (l w - l z).im) z :=
      continuous_im.continuousAt.comp (hl.sub continuousAt_const)
    exact hc.preimage_mem_nhds (by
      rw [sub_self, zero_im]
      exact Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos)
  have heq : l =ᶠ[𝓝 z] fun w => l z + Complex.log (h w / h z) := by
    filter_upwards [him, he] with w hw hew
    have hq : Complex.exp (l w - l z) = h w / h z := by rw [Complex.exp_sub, hew, hz]
    rw [← hq, Complex.log_exp hw.1 hw.2.le]
    ring
  have hd : DifferentiableAt ℂ (fun w => l z + Complex.log (h w / h z)) z := by
    refine (DifferentiableAt.clog (hh.div_const _) ?_).const_add _
    rw [div_self h0]
    exact one_mem_slitPlane
  exact hd.congr_of_eventuallyEq heq

/-- Two arguments in the right half plane whose quotient tends to `1` become equal. -/
theorem tendsto_argDiff {l : Filter ℝ} {p q : ℝ → ℂ} (hp : ∀ᶠ s in l, 0 < (p s).re)
    (hq : ∀ᶠ s in l, 0 < (q s).re) (h : Tendsto (fun s => p s / q s) l (𝓝 1)) :
    Tendsto (fun s => (p s).arg - (q s).arg) l (𝓝 0) := by
  have h1 : Tendsto (fun s => (p s / q s).arg) l (𝓝 0) := by
    have := (continuousAt_arg one_mem_slitPlane).tendsto.comp h
    rwa [arg_one] at this
  refine h1.congr' ?_
  filter_upwards [hp, hq] with s hps hqs
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hps))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hqs))
  have p0 : p s ≠ 0 := fun h => by rw [h, zero_re] at hps; exact lt_irrefl _ hps
  have q0 : q s ≠ 0 := fun h => by rw [h, zero_re] at hqs; exact lt_irrefl _ hqs
  have hπ := Real.pi_pos
  have hi : (q s)⁻¹.arg = -(q s).arg := by
    rw [arg_inv, if_neg (by intro h; linarith)]
  rw [div_eq_mul_inv, arg_mul p0 (inv_ne_zero q0), hi, ← sub_eq_add_neg]
  rw [hi]
  exact ⟨by linarith, by linarith⟩

theorem const_of_int_fullTurn {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ s, ∃ n : ℤ, g s = n * (2 * Real.pi)) (s t : ℝ) : g s = g t := by
  have key : ∀ s t, g s < g t → False := by
    intro s t hst
    obtain ⟨n, hn⟩ := h s
    obtain ⟨m, hm⟩ := h t
    have hπ := Real.pi_pos
    have hnm : n < m := by
      rw [hn, hm] at hst
      exact_mod_cast lt_of_mul_lt_mul_right hst (by positivity)
    have hge : g s + Real.pi ≤ g t := by
      have : ((n : ℝ) + 1) ≤ m := by exact_mod_cast hnm
      rw [hn, hm]; nlinarith
    have hmem : g s + Real.pi ∈ uIcc (g s) (g t) := by
      rw [uIcc_of_le hst.le]; exact ⟨by linarith, hge⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hg.continuousOn hmem
    obtain ⟨k, hk⟩ := h x
    have h2 : ((2 * (k - n) : ℤ) : ℝ) * Real.pi = 1 * Real.pi := by
      push_cast
      linear_combination hx - hk + hn
    have h3 : (2 * (k - n) : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ hπ.ne' h2
    omega
  rcases lt_trichotomy (g s) (g t) with h1 | h1 | h1
  exacts [(key s t h1).elim, h1, (key t s h1).elim]

/-! ## The Möbius ratio on the closed cell -/

open Classical in
/-- `(z - u) / (z - v)` in the logarithmic coordinate, equal to `1` at the two ends. -/
def cellR (u v w : ℂ) : ℂ := if w ∈ diamond then (diaInv w - u) / (diaInv w - v) else 1

theorem cellR_of_mem (u v : ℂ) {w : ℂ} (hw : w ∈ diamond) :
    cellR u v w = (diaInv w - u) / (diaInv w - v) := if_pos hw

theorem cellR_of_notMem (u v : ℂ) {w : ℂ} (hw : w ∉ diamond) : cellR u v w = 1 := if_neg hw

theorem cellR_dia (u v z : ℂ) : cellR u v (dia z) = (z - u) / (z - v) := by
  rw [cellR_of_mem u v (dia_mem z), diaInv_dia]

theorem tendsto_diaInv_cobounded {w : ℂ} (hw : w ∉ diamond) :
    Tendsto diaInv (𝓝[diamond] w) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop.2 fun B => ?_
  have hK : IsClosed (dia '' closedBall 0 B) :=
    ((isCompact_closedBall _ _).image continuous_dia).isClosed
  have hw' : w ∈ (dia '' closedBall 0 B)ᶜ := by
    rintro ⟨z, -, rfl⟩
    exact hw (dia_mem z)
  filter_upwards [nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hw'), self_mem_nhdsWithin] with x hx hxd
  by_contra h
  exact hx ⟨diaInv x, mem_closedBall_zero_iff.2 (not_le.1 h).le, dia_diaInv hxd⟩

theorem tendsto_ratio_one {ι : Type*} {l : Filter ι} {f : ι → ℂ} (u v : ℂ)
    (hf : Tendsto f l (cobounded ℂ)) : Tendsto (fun x => (f x - u) / (f x - v)) l (𝓝 1) := by
  have h1 : Tendsto (fun x => ‖f x - v‖) l atTop := by
    have h := tendsto_norm_atTop_iff_cobounded.2 hf
    refine tendsto_atTop_mono (fun x => norm_sub_norm_le (f x) v) ?_
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right l (-‖v‖) h
  have h2 : Tendsto (fun x => (f x - v)⁻¹) l (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h1)
  have h3 : Tendsto (fun x => 1 + (v - u) * (f x - v)⁻¹) l (𝓝 (1 + (v - u) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h2)
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually_gt_atTop 0] with x hx
  have h0 : f x - v ≠ 0 := norm_pos_iff.1 hx
  rw [eq_div_iff h0, add_mul, mul_assoc, inv_mul_cancel₀ h0]
  ring

theorem continuousOn_cellR (u v : ℂ) {s : Set ℂ} (hs : s ⊆ diamond ∪ {-1, 1})
    (hv : ∀ w ∈ s, w ∈ diamond → diaInv w ≠ v) : ContinuousOn (cellR u v) s := by
  intro w hw
  have hfin : ({-1, 1} : Set ℂ).Finite := toFinite _
  by_cases hd : w ∈ diamond
  · have hnd := isOpen_diamond.mem_nhds hd
    have h1 : ContinuousAt diaInv w := continuousOn_diaInv.continuousAt hnd
    have h2 : ContinuousAt (fun z => (diaInv z - u) / (diaInv z - v)) w :=
      (h1.sub continuousAt_const).div (h1.sub continuousAt_const)
        (sub_ne_zero.2 (hv w hw hd))
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [hnd] with z hz
    exact (cellR_of_mem u v hz).symm
  · have hw1 : w ∈ ({-1, 1} : Set ℂ) := (hs hw).resolve_left hd
    refine ContinuousWithinAt.mono (continuousWithinAt_union.2 ⟨?_, hfin.continuousOn _ w hw1⟩) hs
    change Tendsto (cellR u v) (𝓝[diamond] w) (𝓝 (cellR u v w))
    rw [cellR_of_notMem u v hd]
    refine (tendsto_ratio_one u v (tendsto_diaInv_cobounded hd)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (cellR_of_mem u v hz).symm

/-! ## The parametrization -/

/-- A disk parametrization of a cell: conformal in the logarithmic coordinate, continuous and
injective up to the boundary, with `σ² = R ∘ h`. -/
structure CellParam (a c : Passage) (u₁ u₂ v₁ v₂ : ℝ) (u v : ℂ) (h σ : ℂ → ℂ) : Prop where
  ua : u ∈ downSet a.pos
  uc : u ∈ downSet c.pos
  va : v ∈ upSet a.pos
  vc : v ∈ upSet c.pos
  cont : ContinuousOn h (closedBall 0 1)
  inj : InjOn h (closedBall 0 1)
  image_open : h '' Metric.ball 0 1 = cell a c u₁ u₂ v₁ v₂
  image_closed : h '' closedBall 0 1 = cell a c u₁ u₂ v₁ v₂ ∪ loop a c u₁ u₂ v₁ v₂
  hol : DifferentiableOn ℂ (fun w => diaInv (h w)) (Metric.ball 0 1)
  scont : ContinuousOn σ (closedBall 0 1)
  shol : DifferentiableOn ℂ σ (Metric.ball 0 1)
  sinj : InjOn σ (closedBall 0 1)
  sq : ∀ w ∈ closedBall (0 : ℂ) 1, cellR u v (h w) = σ w ^ 2

theorem loop_mem_diamond_or {w : ℂ} (e : Exc a c u₁ u₂ v₁ v₂) (hw : w ∈ loop a c u₁ u₂ v₁ v₂) :
    w ∈ diamond ∪ {-1, 1} ∧ (w ∈ diamond → w ∈ dia '' range a.pos ∪ dia '' range c.pos) := by
  have key : ∀ (f : ℝ → ℂ), ∀ r ∈ Icc (0 : ℝ) 1, phi f r ∈ diamond ∪ {-1, 1} ∧
      (phi f r ∈ diamond → phi f r ∈ dia '' range f) := by
    intro f r hr
    rcases phi_cases f hr with ⟨-, p⟩ | ⟨-, p⟩ | ⟨-, p⟩ <;> rw [p]
    · exact ⟨Or.inr (Or.inl rfl), fun h => (neg_one_notMem_diamond h).elim⟩
    · exact ⟨Or.inr (Or.inr rfl), fun h => (one_notMem_diamond h).elim⟩
    · exact ⟨Or.inl (dia_mem _), fun _ => mem_image_of_mem _ (mem_range_self _)⟩
  rcases hw with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · have h := key a.pos r ⟨e.v1.1.trans hr.1, hr.2.trans e.v2.2⟩
    exact ⟨h.1, fun hd => Or.inl (h.2 hd)⟩
  · have h := key c.pos r ⟨e.u1.1.trans hr.1, hr.2.trans e.u2.2⟩
    exact ⟨h.1, fun hd => Or.inr (h.2 hd)⟩

theorem exists_cellParam (e : Exc a c u₁ u₂ v₁ v₂) (hs : StripData a b c)
    (ho : OrderedPins a b c) :
    ∃ u v h σ, CellParam a c u₁ u₂ v₁ v₂ u v h σ := by
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  obtain ⟨-, -, hda, hua, -, -, ⟨Y1, hY1⟩, ⟨Z1, hZ1⟩⟩ := ha.sides
  obtain ⟨-, -, hdc, huc, -, -, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩⟩ := hc.sides
  obtain ⟨u, hu1, hu2⟩ : ∃ u, u ∈ downSet a.pos ∧ u ∈ downSet c.pos :=
    ⟨((min Z1 Z2 : ℝ) : ℂ) * I, hZ1 _ (min_le_left _ _), hZ2 _ (min_le_right _ _)⟩
  obtain ⟨v, hv1, hv2⟩ : ∃ v, v ∈ upSet a.pos ∧ v ∈ upSet c.pos :=
    ⟨((max Y1 Y2 : ℝ) : ℂ) * I, hY1 _ (le_max_left _ _), hY2 _ (le_max_right _ _)⟩
  have huv : u ≠ v := fun h => disjoint_left.1 hda hv1 (h ▸ hu1)
  have hoff : ∀ {f : ℝ → ℂ}, upSet f ∪ downSet f = (range f)ᶜ → ∀ z, z ∈ upSet f ∨ z ∈ downSet f →
      z ∉ range f := fun {f} h z hz => by
    have h1 : z ∈ upSet f ∪ downSet f := hz
    rw [h] at h1
    exact h1
  obtain ⟨hDo, hDpre, hDb, hDne, hfr⟩ := cell_props e hs ho
  have hcl := cell_closure e hs ho
  have hDd := cell_diamond e
  have hJ := loop_jordan e hs ho
  have hDg := cell_gap e hs ho
  set D := cell a c u₁ u₂ v₁ v₂ with hD
  set J := loop a c u₁ u₂ v₁ v₂ with hJdef
  set K := D ∪ J with hK
  have hKc : IsCompact K := hcl ▸ hDb.isCompact_closure
  have hKsub : K ⊆ diamond ∪ {-1, 1} := by
    rintro w (hw | hw)
    exacts [Or.inl (hDd hw), (loop_mem_diamond_or e hw).1]
  have hKne : ∀ w ∈ K, w ∈ diamond → diaInv w ≠ u ∧ diaInv w ≠ v := by
    rintro w (hw | hw) hwd
    · obtain ⟨⟨z, hz, rfl⟩, ⟨z', hz', h'⟩⟩ := hDg hw
      cases dia_injective h'
      rw [diaInv_dia]
      exact ⟨fun h => disjoint_left.1 hda hz (h ▸ hu1),
        fun h => disjoint_left.1 hdc (h ▸ hv2) hz'⟩
    · rcases (loop_mem_diamond_or e hw).2 hwd with ⟨z, ⟨s, rfl⟩, rfl⟩ | ⟨z, ⟨s, rfl⟩, rfl⟩
      · rw [diaInv_dia]
        exact ⟨fun h => hoff hua u (Or.inr hu1) ⟨s, h⟩, fun h => hoff hua v (Or.inl hv1) ⟨s, h⟩⟩
      · rw [diaInv_dia]
        exact ⟨fun h => hoff huc u (Or.inr hu2) ⟨s, h⟩, fun h => hoff huc v (Or.inl hv2) ⟨s, h⟩⟩
  have hR0 : ∀ w ∈ K, cellR u v w ≠ 0 := by
    intro w hw
    by_cases hd : w ∈ diamond
    · rw [cellR_of_mem u v hd]
      exact div_ne_zero (sub_ne_zero.2 (hKne w hw hd).1) (sub_ne_zero.2 (hKne w hw hd).2)
    · rw [cellR_of_notMem u v hd]; exact one_ne_zero
  have hRc : ContinuousOn (cellR u v) K :=
    continuousOn_cellR u v hKsub fun w hw hd => (hKne w hw hd).2
  -- the logarithm, through a disk chart of the cell
  have hDball : D ⊆ Metric.ball 0 1 := by
    intro w hw
    have h1 : |w.re| + |w.im| < 1 := hDd hw
    exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt h1)
  obtain ⟨g₁, -, g₁c, g₁i, -, g₁cl⟩ := disk_chart hJ hDo ⟨hDne, hDpre⟩ hDball hfr
  rw [hcl] at g₁cl
  change g₁ '' closedBall 0 1 = K at g₁cl
  have g₁m : MapsTo g₁ (closedBall 0 1) K := fun z hz => g₁cl ▸ mem_image_of_mem _ hz
  obtain ⟨L₀, L₀c, L₀e⟩ := exists_log_closedBall (hRc.comp g₁c g₁m) fun z hz => hR0 _ (g₁m hz)
  set gi := Function.invFunOn g₁ (closedBall 0 1) with hgi
  have gic : ContinuousOn gi K := g₁cl ▸ continuousOn_invFunOn_compact (isCompact_closedBall _ _) g₁c g₁i
  have gim : MapsTo gi K (closedBall 0 1) := fun w hw =>
    Function.invFunOn_mem (g₁cl.symm ▸ hw : w ∈ g₁ '' closedBall 0 1)
  have gie : ∀ w ∈ K, g₁ (gi w) = w := fun w hw =>
    Function.invFunOn_eq (g₁cl.symm ▸ hw : w ∈ g₁ '' closedBall 0 1)
  set L : ℂ → ℂ := fun w => L₀ (gi w) with hL
  have hLc : ContinuousOn L K := L₀c.comp gic gim
  have hLe : ∀ w ∈ K, Complex.exp (L w) = cellR u v w := by
    intro w hw
    have h := L₀e (gi w) (gim hw)
    rw [Function.comp_apply, gie w hw] at h
    exact h
  -- the square root
  obtain ⟨M, hM⟩ : ∃ M, ∀ w ∈ K, ‖Complex.exp (L w / 2)‖ ≤ M :=
    hKc.exists_bound_of_continuousOn (Complex.continuous_exp.comp_continuousOn (hLc.div_const 2))
  have hM0 : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hDne
    exact (norm_nonneg _).trans (hM y (Or.inl hy))
  set r : ℝ := 1 / (M + 1) with hr
  have hr0 : 0 < r := by positivity
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  set S : ℂ → ℂ := fun w => r * Complex.exp (L w / 2) with hS
  have hSc : ContinuousOn S K :=
    continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (hLc.div_const 2))
  have hSsq : ∀ w ∈ K, cellR u v w = (S w / r) ^ 2 := by
    intro w hw
    rw [hS]
    simp only
    rw [mul_div_cancel_left₀ _ hrc, ← hLe w hw, sq, ← Complex.exp_add, add_halves]
  have hSball : ∀ w ∈ K, S w ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff, hS]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hr, div_mul_eq_mul_div, one_mul,
      div_lt_one (by positivity)]
    linarith [hM w hw]
  -- the two ends get opposite values
  have hends : (-1 : ℂ) ∈ K → (1 : ℂ) ∈ K → S 1 = -S (-1) := by
    intro hm hp
    have hloop : ∀ w : ℂ, w ∈ K → w ∉ diamond → w ∈ J := fun w hw hd =>
      hw.resolve_left fun h => hd (hDd h)
    have hw1 : v₁ = 0 := by
      rcases hloop _ hm neg_one_notMem_diamond with ⟨s, hs1, es⟩ | ⟨s, hs1, es⟩
      · have : s = 0 := injOn_phi ha ⟨e.v1.1.trans hs1.1, hs1.2.trans e.v2.2⟩ ⟨le_rfl, zero_le_one⟩
          (by rw [es, phi_zero])
        exact le_antisymm (this ▸ hs1.1) e.v1.1
      · have h0 : s = 0 := injOn_phi hc ⟨e.u1.1.trans hs1.1, hs1.2.trans e.u2.2⟩ ⟨le_rfl, zero_le_one⟩
          (by rw [es, phi_zero])
        have hu0 : u₁ = 0 := le_antisymm (h0 ▸ hs1.1) e.u1.1
        exact injOn_phi ha e.v1 ⟨le_rfl, zero_le_one⟩ (by rw [e.e1, hu0, phi_zero, phi_zero])
    have hw2 : v₂ = 1 := by
      rcases hloop _ hp one_notMem_diamond with ⟨s, hs1, es⟩ | ⟨s, hs1, es⟩
      · have : s = 1 := injOn_phi ha ⟨e.v1.1.trans hs1.1, hs1.2.trans e.v2.2⟩ ⟨zero_le_one, le_rfl⟩
          (by rw [es, phi_one])
        exact le_antisymm e.v2.2 (this ▸ hs1.2)
      · have h0 : s = 1 := injOn_phi hc ⟨e.u1.1.trans hs1.1, hs1.2.trans e.u2.2⟩ ⟨zero_le_one, le_rfl⟩
          (by rw [es, phi_one])
        have hu0 : u₂ = 1 := le_antisymm e.u2.2 (h0 ▸ hs1.2)
        exact injOn_phi ha e.v2 ⟨zero_le_one, le_rfl⟩ (by rw [e.e2, hu0, phi_one, phi_one])
    have hA : ∀ s, dia (a.pos s) ∈ K := by
      intro s
      refine Or.inr (Or.inl ⟨logistic s, ?_, phi_logistic _ _⟩)
      rw [hw1, hw2]
      exact Ioo_subset_Icc_self (logistic_mem s)
    obtain ⟨α, αc, αa, αb, αt⟩ := (lineArg_sides ha).2 u hu1
    obtain ⟨β, βc, βa, βb, βt⟩ := (lineArg_sides ha).1 v hv1
    have hLA : Continuous fun s => L (dia (a.pos s)) :=
      hLc.comp_continuous (continuous_dia.comp ha.cont) hA
    set G : ℝ → ℝ := fun s => (L (dia (a.pos s))).im - (α s - β s) with hG
    have hGc : Continuous G := (continuous_im.comp hLA).sub (αc.sub βc)
    have hGn : ∀ s, ∃ n : ℤ, G s = n * (2 * Real.pi) := by
      intro s
      set z := a.pos s with hz
      have h1 : Complex.exp (L (dia z)) = (u - z) / (v - z) := by
        rw [hLe _ (hA s), cellR_dia, ← neg_sub u z, ← neg_sub v z, neg_div_neg_eq]
      have hn1 : (0 : ℝ) < ‖u - z‖ := norm_pos_iff.2 (αa s).1
      have hn2 : (0 : ℝ) < ‖v - z‖ := norm_pos_iff.2 (βa s).1
      have h2 : (u - z) / (v - z) =
          ((‖u - z‖ / ‖v - z‖ : ℝ) : ℂ) * Complex.exp (((α s - β s : ℝ) : ℂ) * I) := by
        conv_lhs => rw [(αa s).2, (βa s).2]
        rw [cis, cis, ← hz, ofReal_div, ofReal_sub, sub_mul, Complex.exp_sub, mul_div_mul_comm]
      have h3 : Real.exp (L (dia z)).re = ‖u - z‖ / ‖v - z‖ := by
        have := congrArg norm (h1.trans h2)
        rwa [Complex.norm_exp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_pos hn1 hn2).le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
      have h4 : Complex.exp (((L (dia z)).im : ℂ) * I) = Complex.exp (((α s - β s : ℝ) : ℂ) * I) := by
        have := h1.trans h2
        rw [← h3, ofReal_exp] at this
        conv_lhs at this => rw [← re_add_im (L (dia z)), Complex.exp_add]
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) this
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp [hG, ← hz] at this ⊢
      linarith
    have hre : Tendsto (fun s => (a.pos s).re) atBot atBot := ha.lo
    have hre' : Tendsto (fun s => (a.pos s).re) atTop atTop := ha.hi
    have hcob : ∀ {l : Filter ℝ}, Tendsto (fun s => ‖(a.pos s).re‖) l atTop →
        Tendsto a.pos l (cobounded ℂ) := by
      intro l h
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun s => Complex.abs_re_le_norm _) h
    have cb : Tendsto a.pos atBot (cobounded ℂ) :=
      hcob (tendsto_abs_atBot_atTop.comp hre)
    have ct : Tendsto a.pos atTop (cobounded ℂ) :=
      hcob (tendsto_abs_atTop_atTop.comp hre')
    have lim0 : Tendsto (fun s => α s - β s) atBot (𝓝 0) := by
      have h : Tendsto (fun s => (u - a.pos s).arg - (v - a.pos s).arg) atBot (𝓝 0) := by
        refine tendsto_argDiff ?_ ?_ ?_
        · filter_upwards [hre.eventually_lt_atBot u.re] with s hs
          simpa using hs
        · filter_upwards [hre.eventually_lt_atBot v.re] with s hs
          simpa using hs
        · refine (tendsto_ratio_one u v cb).congr fun s => ?_
          rw [← neg_sub u, ← neg_sub v, neg_div_neg_eq]
      refine h.congr' ?_
      filter_upwards [αb, βb] with s h1 h2
      rw [h1, h2]
    have lim1 : Tendsto (fun s => α s - β s) atTop (𝓝 (0 - 2 * Real.pi)) := by
      have h : Tendsto (fun s => (a.pos s - u).arg - (a.pos s - v).arg) atTop (𝓝 0) := by
        refine tendsto_argDiff ?_ ?_ (tendsto_ratio_one u v ct)
        · filter_upwards [hre'.eventually_gt_atTop u.re] with s hs
          simpa using hs
        · filter_upwards [hre'.eventually_gt_atTop v.re] with s hs
          simpa using hs
      refine (h.sub_const (2 * Real.pi)).congr' ?_
      filter_upwards [αt, βt] with s h1 h2
      rw [h1, h2]
      simp only [fullTurn, Int.cast_neg, Int.cast_one, Int.cast_zero]
      ring
    have tend : ∀ {l : Filter ℝ} {t : ℝ} {e : ℂ}, Tendsto logistic l (𝓝 t) → phi a.pos t = e →
        e ∈ K → Tendsto (fun s => (L (dia (a.pos s))).im) l (𝓝 (L e).im) := by
      intro l t e hl he heK
      have h1 : Tendsto (fun s => dia (a.pos s)) l (𝓝[K] e) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hA⟩
        have h := ((continuous_phi ha).tendsto t).comp hl
        rw [he] at h
        exact h.congr fun s => phi_logistic _ _
      exact (continuous_im.tendsto _).comp ((hLc e heK).tendsto.comp h1)
    have G0 : G 0 = (L (-1)).im := by
      have h := (tend tendsto_logistic_atBot (phi_zero _) hm).sub lim0
      rw [sub_zero] at h
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s =>
        const_of_int_fullTurn hGc hGn 0 s) h
    have G1 : G 0 = (L 1).im - (0 - 2 * Real.pi) := by
      have h := (tend tendsto_logistic_atTop (phi_one _) hp).sub lim1
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s =>
        const_of_int_fullTurn hGc hGn 0 s) h
    have hre0 : ∀ w : ℂ, w ∈ K → w ∉ diamond → (L w).re = 0 := by
      intro w hw hd
      have h := congrArg norm (hLe w hw)
      rw [cellR_of_notMem u v hd, Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h
      exact h
    have hL1 : L 1 = L (-1) - 2 * Real.pi * I := by
      apply Complex.ext
      · rw [hre0 1 hp one_notMem_diamond]
        simp [hre0 (-1) hm neg_one_notMem_diamond]
      · simp
        linarith
    rw [hS]
    simp only
    rw [hL1, show (L (-1) - 2 * Real.pi * I) / 2 = L (-1) / 2 - Real.pi * I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have hSi : InjOn S K := by
    intro w hw w' hw' h
    have hR : cellR u v w = cellR u v w' := by rw [hSsq w hw, hSsq w' hw', h]
    have hne1 : ∀ x ∈ K, x ∈ diamond → cellR u v x ≠ 1 := by
      intro x hx hd h1
      rw [cellR_of_mem u v hd, div_eq_one_iff_eq (sub_ne_zero.2 (hKne x hx hd).2)] at h1
      exact huv (by linear_combination -h1)
    by_cases hd : w ∈ diamond <;> by_cases hd' : w' ∈ diamond
    · have h1 := sub_ne_zero.2 (hKne w hw hd).2
      have h2 := sub_ne_zero.2 (hKne w' hw' hd').2
      rw [cellR_of_mem u v hd, cellR_of_mem u v hd', div_eq_div_iff h1 h2] at hR
      have : (u - v) * (diaInv w - diaInv w') = 0 := by linear_combination hR
      have h3 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 huv))
      rw [← dia_diaInv hd, ← dia_diaInv hd', h3]
    · exact (hne1 w hw hd (hR.trans (cellR_of_notMem u v hd'))).elim
    · exact (hne1 w' hw' hd' (hR.symm.trans (cellR_of_notMem u v hd))).elim
    · have m : ∀ x ∈ K, x ∉ diamond → x = -1 ∨ x = 1 := fun x hx hxd =>
        (hKsub hx).resolve_left hxd
      have S0 : S (-1) ≠ 0 := mul_ne_zero hrc (Complex.exp_ne_zero _)
      rcases m w hw hd with rfl | rfl <;> rcases m w' hw' hd' with rfl | rfl
      · rfl
      · rw [hends hw hw'] at h
        exact (S0 (by linear_combination h / 2)).elim
      · rw [hends hw' hw] at h
        exact (S0 (by linear_combination -h / 2)).elim
      · rfl
  -- the image of the cell is a Jordan domain
  have hUo : IsOpen (dia ⁻¹' D) := hDo.preimage continuous_dia
  have hUim : dia ⁻¹' D = diaInv '' D := by
    ext z
    constructor
    · exact fun hz => ⟨dia z, hz, diaInv_dia z⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_preimage, dia_diaInv (hDd hw)]
      exact hw
  have hUpre : IsPreconnected (dia ⁻¹' D) :=
    hUim ▸ hDpre.image _ (continuousOn_diaInv.mono hDd)
  have hFd : DifferentiableOn ℂ (fun z => S (dia z)) (dia ⁻¹' D) := by
    intro z hz
    have hnd : dia ⁻¹' D ∈ 𝓝 z := hUo.mem_nhds hz
    have h1 : ContinuousAt (fun z => L (dia z)) z := by
      have : ContinuousOn (fun z => L (dia z)) (dia ⁻¹' D) :=
        hLc.comp continuous_dia.continuousOn fun x hx => Or.inl hx
      exact this.continuousAt hnd
    have hzv : z - v ≠ 0 := by
      have h := (hKne (dia z) (Or.inl hz) (dia_mem z)).2
      rw [diaInv_dia] at h
      exact sub_ne_zero.2 h
    have h2 : DifferentiableAt ℂ (fun z => L (dia z)) z := by
      refine differentiableAt_of_exp_eq (h := fun z => (z - u) / (z - v)) h1
        ((differentiableAt_id.sub_const u).div (differentiableAt_id.sub_const v) hzv) ?_
      filter_upwards [hnd] with x hx
      rw [hLe _ (Or.inl hx), cellR_dia]
    exact ((h2.div_const 2).cexp.const_mul (r : ℂ)).differentiableWithinAt
  have hWim : (fun z => S (dia z)) '' (dia ⁻¹' D) = S '' D := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_image_of_mem _ hz
    · rintro ⟨w, hw, rfl⟩
      exact ⟨diaInv w, by rw [mem_preimage, dia_diaInv (hDd hw)]; exact hw,
        by simp only [dia_diaInv (hDd hw)]⟩
  set W := S '' D with hW
  have hDK : D ⊆ K := subset_union_left
  have hJK : J ⊆ K := subset_union_right
  have hDJ : Disjoint D J := by
    rw [← hfr]
    exact disjoint_left.2 fun x hx hf => hf.2 (hDo.interior_eq.symm ▸ hx)
  have hWo : IsOpen W := by
    rcases (hFd.analyticOnNhd hUo).is_constant_or_isOpen hUpre with ⟨k, hk⟩ | h
    · exfalso
      obtain ⟨y, hy⟩ := hDne
      have hzU : diaInv y ∈ dia ⁻¹' D := by rw [mem_preimage, dia_diaInv (hDd hy)]; exact hy
      have h1 : ∀ᶠ x in 𝓝[≠] (diaInv y), x ∈ dia ⁻¹' D ∧ x ≠ diaInv y := by
        filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hzU), self_mem_nhdsWithin] with x h1 h2
        exact ⟨h1, h2⟩
      obtain ⟨x, hx, hxne⟩ := h1.exists
      have h2 : S (dia x) = S (dia (diaInv y)) := by rw [hk x hx, hk _ hzU]
      exact hxne (dia_injective (hSi (hDK hx) (hDK hzU) h2))
    · rw [← hWim]; exact h _ Subset.rfl hUo
  have hWc : IsConnected W := ⟨hDne.image _, hDpre.image _ (hSc.mono hDK)⟩
  have hWball : W ⊆ Metric.ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hSball w (hDK hw)
  have hWcl : closure W = S '' K := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono hDK) (hKc.image_of_continuousOn hSc).isClosed
    · have h : ContinuousOn S (closure D) := by rw [hcl]; exact hSc
      have := h.image_closure
      rwa [hcl] at this
  have hWfr : frontier W = S '' J := by
    rw [frontier, hWo.interior_eq, hWcl]
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hn⟩
      exact mem_image_of_mem _ (hx.resolve_left fun h => hn (mem_image_of_mem _ h))
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem _ (hJK hx), ?_⟩
      rintro ⟨x', hx', h⟩
      cases hSi (hDK hx') (hJK hx) h
      exact disjoint_left.1 hDJ hx' hx
  have hSJ : IsJordanCurve (S '' J) := by
    obtain ⟨γ, γc, γi, γim⟩ := hJ
    have γm : MapsTo γ (sphere 0 1) K := fun x hx => hJK (γim ▸ mem_image_of_mem _ hx)
    refine ⟨S ∘ γ, hSc.comp γc γm, fun x hx y hy h => γi hx hy (hSi (γm hx) (γm hy) h), ?_⟩
    rw [image_comp, γim]
  obtain ⟨g, gd, gc, gi', gball, gcl⟩ := disk_chart hSJ hWo hWc hWball hWfr
  rw [hWcl] at gcl
  set Si := Function.invFunOn S K with hSidef
  have Sic : ContinuousOn Si (S '' K) := continuousOn_invFunOn_compact hKc hSc hSi
  have gm : MapsTo g (closedBall 0 1) (S '' K) := fun z hz => gcl ▸ mem_image_of_mem _ hz
  have Sim : ∀ y ∈ S '' K, Si y ∈ K := fun y hy => Function.invFunOn_mem hy
  have Sie : ∀ y ∈ S '' K, S (Si y) = y := fun y hy => Function.invFunOn_eq hy
  set h : ℂ → ℂ := fun z => Si (g z) with hh
  have hhK : ∀ z ∈ closedBall (0 : ℂ) 1, h z ∈ K := fun z hz => Sim _ (gm hz)
  have hhc : ContinuousOn h (closedBall 0 1) := Sic.comp gc gm
  have hhD : h '' Metric.ball 0 1 = D := by
    change (Si ∘ g) '' Metric.ball 0 1 = D
    rw [image_comp, gball, hW]
    exact (hSi.leftInvOn_invFunOn.mono hDK).image_image
  have hsq : ∀ w ∈ closedBall (0 : ℂ) 1, cellR u v (h w) = (g w / r) ^ 2 := by
    intro w hw
    rw [hSsq _ (hhK w hw), show S (h w) = g w from Sie _ (gm hw)]
  refine ⟨u, v, h, fun z => g z / r, hu1, hu2, hv1, hv2, hhc, ?_, hhD, ?_, ?_,
    gc.div_const _, gd.div_const _, ?_, hsq⟩
  · intro x hx y hy hxy
    have h1 := congrArg S hxy
    rw [show S (h x) = g x from Sie _ (gm hx), show S (h y) = g y from Sie _ (gm hy)] at h1
    exact gi' hx hy h1
  · change (Si ∘ g) '' closedBall 0 1 = K
    rw [image_comp, gcl]
    exact hSi.leftInvOn_invFunOn.image_image
  · have hz : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        diaInv (h w) = (v * (g w / r) ^ 2 - u) / ((g w / r) ^ 2 - 1) ∧ (g w / r) ^ 2 - 1 ≠ 0 := by
      intro w hw
      have hwD : h w ∈ D := hhD ▸ mem_image_of_mem _ hw
      have h1 := hsq w (ball_subset_closedBall hw)
      rw [cellR_of_mem u v (hDd hwD)] at h1
      have h2 := sub_ne_zero.2 (hKne _ (Or.inl hwD) (hDd hwD)).2
      rw [div_eq_iff h2] at h1
      have h3 : (g w / r) ^ 2 - 1 ≠ 0 := fun h0 => by
        rw [sub_eq_zero.1 h0, one_mul] at h1
        exact huv (by linear_combination -h1)
      refine ⟨?_, h3⟩
      rw [eq_div_iff h3]
      linear_combination -h1
    have hd : DifferentiableOn ℂ (fun w => (v * (g w / r) ^ 2 - u) / ((g w / r) ^ 2 - 1))
        (Metric.ball 0 1) :=
      (((gd.div_const _).pow 2).const_mul v |>.sub_const u).div
        (((gd.div_const _).pow 2).sub_const 1) fun w hw => (hz w hw).2
    exact hd.congr fun w hw => (hz w hw).1
  · intro x hx y hy hxy
    exact gi' hx hy ((div_left_inj' hrc).1 hxy)

end IGBlueprint.Lib.N29_5
